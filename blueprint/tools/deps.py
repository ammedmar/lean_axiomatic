"""Compare the \\uses of the blueprint with the dependencies of the Lean declarations.

Usage, from the repository root, after `lake build`:
    python3 blueprint/tools/deps.py .

It does not load Lean: it reads the .ilean files that Lake writes for every
module, which list, for each declaration, the constants referenced in its
source. For every node with \\lean names it collects the other nodes reached
through declarations that belong to no node, and compares them with the
node's \\uses (statement and proof), up to transitivity in either graph. It also
checks that every \\lean name is a declaration of the project, as checkdecls
does.
"""
import json, re, glob, sys, collections
root = sys.argv[1]
ileans = glob.glob(f"{root}/.lake/build/lib/lean/LeanAxiomatic/**/*.ilean", recursive=True)
decls = {}      # name -> module
edges = collections.defaultdict(set)   # user decl -> used decls
for f in ileans:
    d = json.load(open(f))
    mod = d["module"]
    for n in d["decls"]:
        decls[n] = mod
    for k, v in d["references"].items():
        c = json.loads(k).get("c")
        if not c: continue
        used = c["n"]
        for u in v["usages"]:
            if len(u) > 4 and u[4]:
                edges[u[4]].add(used)
def owner(n):
    while n not in decls and "." in n:
        n = n.rsplit(".", 1)[0]
    return n if n in decls else None
G = collections.defaultdict(set)
for a, bs in edges.items():
    oa = owner(a)
    if not oa: continue
    for b in bs:
        ob = owner(b)
        if ob and ob != oa: G[oa].add(ob)
# --- parse content.tex
tex = open(f"{root}/blueprint/src/content.tex").read() + open(f"{root}/blueprint/src/formalization.tex").read()
envs = "definition|lemma|theorem|corollary|utheorem|ulemma|proposition"
nodes = collections.OrderedDict()
pat = re.compile(r"\\begin\{(%s)\}(\[[^\]]*\])?(.*?)\\end\{\1\}(\s*\\begin\{proof\}(.*?)\\end\{proof\})?" % envs, re.S)
for m in pat.finditer(tex):
    body, proof = m.group(3), m.group(5) or ""
    lab = re.search(r"\\label\{([^}]*)\}", body)
    if not lab: continue
    lean = re.search(r"\\lean\{([^}]*)\}", body)
    names = [x.strip() for x in lean.group(1).split(",")] if lean else []
    def uses(s): return {x.strip() for u in re.findall(r"\\uses\{([^}]*)\}", s) for x in u.split(",")}
    nodes[lab.group(1)] = dict(lean=names, suses=uses(body), puses=uses(proof),
                               leanok_s="\\leanok" in body, leanok_p="\\leanok" in proof, has_proof=bool(m.group(4)))
missing = [(l, n) for l, v in nodes.items() for n in v["lean"] if n not in decls]
print("== \\lean names not found among project declarations:", missing or "none")
labels = set(nodes)
bad = [(l, u) for l, v in nodes.items() for u in v["suses"] | v["puses"] if u not in labels]
print("== \\uses targets that are not nodes:", bad or "none")
dn = {}
for l, v in nodes.items():
    for n in v["lean"]:
        if n in dn: print("duplicate", n, dn[n], l)
        dn[n] = l
res = {}
for l, v in nodes.items():
    if not v["lean"]: continue
    found, seen = set(), set(v["lean"])
    stack = list(v["lean"])
    while stack:
        d = stack.pop()
        for e in G[d]:
            if e in seen: continue
            seen.add(e)
            if e in dn and dn[e] != l:
                found.add(dn[e])
            else:
                stack.append(e)
    res[l] = found
def closure(start, graph):
    out, st = set(), list(start)
    while st:
        x = st.pop()
        for y in graph.get(x, ()):
            if y not in out: out.add(y); st.append(y)
    return out
BP = {l: v["suses"] | v["puses"] for l, v in nodes.items()}
LG = {l: res.get(l, set()) | (set() if nodes[l]["lean"] else BP[l]) for l in nodes}
print("== comparison, modulo transitivity (node: Lean dependency missing from blueprint | blueprint dependency absent in Lean)")
for l, v in nodes.items():
    if not v["lean"]: continue
    bp = BP[l]
    a = {x for x in res[l] - bp if x not in closure(bp, BP)}
    b = {x for x in bp - res[l] if x not in closure(res[l], LG)}
    if a or b:
        print(f"{l}:\n   Lean only: {sorted(a)}\n   blueprint only: {sorted(b)}")

