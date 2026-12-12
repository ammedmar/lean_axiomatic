"""Build blueprint/src/content.tex from the paper's sections.

Usage, from the root of this repository:
    python3 blueprint/tools/build_content.py PAPER blueprint/src/content.tex

PAPER is the path of a git checkout of the paper's repository,
https://github.com/ammedmar/axiomatic, at the commit recorded under "Paper
version" in README.md. The script reads PAPER/sec/*.tex and writes the commit
of the checkout in the header of content.tex. It refuses to run if PAPER is
not a git checkout or if PAPER/sec has uncommitted changes, so that
content.tex always corresponds to a commit of the paper.

The paper's text is kept; the transformations are listed in the header written
at the top of content.tex. Every edit is an exact string replacement that must
match once, so the script fails loudly if the paper changes where it edits.
The last chapter is blueprint/src/formalization.tex (hand-written) and the
bibliography blueprint/src/bibliography.tex (generated with BibTeX from the
paper's aux/*.bib; regenerate it when the paper cites a new work).
"""
import os, re, subprocess, sys

if len(sys.argv) != 3:
    raise SystemExit(__doc__)
PAPER = sys.argv[1]  # checkout of ammedmar/axiomatic
OUT = sys.argv[2]
SEC = os.path.join(PAPER, "sec")
if not os.path.isdir(SEC):
    raise SystemExit(f"{PAPER} is not a checkout of the paper: it has no folder sec/")

def git(*args):
    r = subprocess.run(["git", "-C", PAPER, *args], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"{PAPER} is not a git checkout of the paper:\n{r.stderr.strip()}")
    return r.stdout.strip()

# The checkout must be the root of the paper's repository, not a folder inside
# another repository (in which a copy of the paper is not version controlled).
if os.path.realpath(git("rev-parse", "--show-toplevel")) != os.path.realpath(PAPER):
    raise SystemExit(f"{PAPER} is not the root of a git checkout of the paper")
if git("status", "--porcelain", "--", "sec"):
    raise SystemExit(f"{SEC} has uncommitted changes; commit or discard them first")
COMMIT = git("rev-parse", "HEAD")

def load(name):
    s = open(f"{SEC}/{name}.tex").read()
    # drop full-line comments (paper drafts kept as comments), keep the text
    lines = [l for l in s.split("\n") if not re.match(r"^\s*%", l)]
    s = "\n".join(lines)
    s = re.sub(r"\\section\*", r"\\chapter*", s)
    s = re.sub(r"\\subsection\*", r"\\section*", s)
    s = re.sub(r"\\section\{", r"\\chapter{", s)
    s = re.sub(r"\\subsection\{", r"\\section{", s)
    return s

def sub(s, old, new, count=1):
    n = s.count(old)
    if n != count:
        raise SystemExit(f"expected {count} occurrence(s), found {n}:\n{old[:200]}")
    return s.replace(old, new)

def wrap(s, start, end, env, header, title=None):
    """Wrap the paper text from `start` to the end of `end` in an environment."""
    i = s.index(start)
    assert s.count(start) == 1, start
    j = s.index(end, i) + len(end)
    opt = f"[{title}]" if title else ""
    return s[:i] + f"\\begin{{{env}}}{opt}{header}\n" + s[i:j] + f"\n\\end{{{env}}}" + s[j:]

L = lambda *names: "\\lean{" + ", ".join(names) + "}"
NS = "LeanAxiomatic."
def l(*names):
    return L(*[n if n.startswith(("SemiSSet", "SSet", "SemiSimplexCategory")) else NS + n for n in names])

out = []
# ------------------------------------------------------------------ abstract, introduction
s = load("abstract")
out.append(s)
s = load("introduction") + "\n" + load("outline") + "\n" + load("acknowledgment")
out.append(s)

# ------------------------------------------------------------------ s:statement
s = load("statement")
s = sub(s, r"""\[
\begin{tikzcd}[column sep=20pt]
W = \Big(
\Ftwo[\Sym_2]\{e_0\} &
\Ftwo[\Sym_2]\{e_1\} \arrow[l, "\ 1+T"'] &
\arrow[l, "\ 1+T"'] \dotsb \Big)
\end{tikzcd}
\]""", r"""\[
W = \Big(
\Ftwo[\Sym_2]\{e_0\} \xleftarrow{\ 1+T\ }
\Ftwo[\Sym_2]\{e_1\} \xleftarrow{\ 1+T\ }
\dotsb \Big)
\]""")
s = wrap(s, "Let\n\\[\nW =", "by $\\Ftwo[\\Sym_2]$-modules.", "definition",
         "\\label{def:W}\n" + l("SymTwo", "GroupRing", "W", "W.e", "W.d_e", "W.exactAt_succ", "W.range_d_one_zero",
                                 "W.augmentation_surjective") + "\\leanok\n", "the complex $W$")
s = sub(s, "by $\\Ftwo[\\Sym_2]$-modules.\n\\end{definition}", "by $\\Ftwo[\\Sym_2]$-modules.\n"
        r"""\formalnote{\texttt{W} (\texttt{W.lean}) is a chain complex of $\Ftwo[\Sym_2]$-modules with $\bd e_{i+1} = (1+T)e_i$. That it is a resolution of $\Ftwo$ is formalized as follows: its homology vanishes in positive degrees (\texttt{W.exactAt\_succ}), and the image of $1+T \colon W_1 \to W_0$ is the kernel of the augmentation $\Ftwo[\Sym_2] \to \Ftwo$, which is surjective (\texttt{W.range\_d\_one\_zero}, \texttt{W.augmentation\_surjective}). Minimality is not stated.}"""
        "\n\\end{definition}")
s = sub(s, "or $\\phi(e_i) = Te_i$.\n", "or $\\phi(e_i) = Te_i$.\n"
        "\\formalnote{Formalized as \\cref{lem:aut_W}.}\n")
s = sub(s, r"""\begin{center}
	\begin{tikzcd}[column sep=5, row sep=15]
		W \displaytensor_{\F[\Sym_2]} A^{\ot 2} \arrow[dr, in=180, out=-90, "\mu"'] \arrow[rr, "\phi \, \ot \, \id \, "] & &
		W \displaytensor_{\F[\Sym_2]} A^{\ot 2}. \arrow[dl, in=0, out=-90, "\mu'"] \\
		& A &
	\end{tikzcd}
\end{center}""", r"""\[
\begin{array}{ccc}
W \ot_{\F[\Sym_2]} A^{\ot 2} & \xrightarrow{\ \phi \ot \id\ } & W \ot_{\F[\Sym_2]} A^{\ot 2} \\
& {\scriptstyle\mu}\searrow \qquad \swarrow{\scriptstyle\mu'} & \\
& A. &
\end{array}
\]""")
s = wrap(s, "A \\defn{\\mbox{cup-$i$} product structure}", "& A. &\n\\end{array}\n\\]", "definition",
         "\\label{def:cup_i_structure}\n" + l("cupPrev", "CupIStructure") + "\\leanok\n\\uses{def:W, def:bridge}\n",
         "cup-$i$ product structure")
s = sub(s, "\\end{array}\n\\]\n\\end{definition}", "\\end{array}\n\\]\n"
        r"""\formalnote{The unpacked form is the definition (D3 in \cref{def:bridge}): the products $\cup_i$ with the degree condition and the defining identity. Isomorphisms are twists (D5). The equivalence of these definitions with chain maps out of $W \ot_{\F[\Sym_2]} A^{\ot 2}$, in curried form, and with automorphisms of $W$ is \cref{lem:w_structure} and \cref{lem:iso_aut_W}.}"""
        "\n\\end{definition}")
s = wrap(s, "A \\defn{(semi-)simplicial \\mbox{cup-$i$} construction}", "compatibility with degeneracy maps (\\cref{l:simplicial_from_semisimplicial}).", "definition",
         "\\label{def:cup_i_construction}\n" + l("CupIConstruction", "CupIConstruction.IsIsomorphic", "CupIConstruction.IsSimplicial")
         + "\\leanok\n\\uses{def:cup_i_structure, def:bridge}\n", "cup-$i$ construction")
s = sub(s, "compatibility with degeneracy maps (\\cref{l:simplicial_from_semisimplicial}).\n\\end{definition}", "compatibility with degeneracy maps (\\cref{l:simplicial_from_semisimplicial}).\n"
        "\\formalnote{Naturality is stated for semi-simplicial maps (D1, D3). A simplicial construction is a "
        "semi-simplicial one whose products preserve the cochains vanishing on degenerate simplices (D4); an "
        "isomorphism is a choice of $\\varepsilon_i \\in \\set{0,1}$ for each $i$, transposing the arguments of "
        "$\\cup_i$ when $\\varepsilon_i = 1$ (D5); by \\cref{lem:iso_aut_W} this is a single automorphism of $W$ "
        "inducing a \\mbox{cup-$i$} isomorphism for every $X$.}\n\\end{definition}")
s = wrap(s, "The \\defn{zero \\mbox{cup-$i$} construction}", "Any other construction is said to be \\defn{non-zero}.",
         "definition", "\\label{def:nonzero}\n" + l("CupIConstruction.IsNonzero") + "\\leanok\n\\uses{def:cup_i_construction}\n",
         "non-zero")
s = wrap(s, "Below we identify simplices", "whenever $\\bars{x} \\neq i$ or $\\bars{x'} \\neq i$.", "definition",
         "\\label{def:axioms}\n" + l("CupIConstruction.IsIrreducible", "CupIConstruction.IsFree")
         + "\\leanok\n\\uses{def:cup_i_construction, def:bridge}\n", "irreducible, free")
s = sub(s, "whenever $\\bars{x} \\neq i$ or $\\bars{x'} \\neq i$.\n\\end{definition}",
        "whenever $\\bars{x} \\neq i$ or $\\bars{x'} \\neq i$.\n"
        "\\formalnote{As here, both axioms are stated on the standard semi-simplices $\\simplex^n$ (D6). Stated for the "
        "simplices of an arbitrary semi-simplicial set they would fail for the canonical construction "
        "(\\texttt{FORMALIZATION\\_PLAN.md}, D6).}\n\\end{definition}")
s = sub(s, r"""\textit{There is up to isomorphism only one non-zero, irreducible and free semi-simplicial \mbox{cup-$i$} construction.
Furthermore, it is simplicial.}""", r"""\begin{theorem}[Main Theorem]\label{t:main}
""" + l("MainTheoremBridge", "main_theorem_bridge") + r"""\leanok
\uses{def:cup_i_construction, def:nonzero, def:axioms}
There is up to isomorphism only one non-zero, irreducible and free semi-simplicial \mbox{cup-$i$} construction.
Furthermore, it is simplicial.
\end{theorem}

\begin{proof}
\leanok
\uses{t:main_coefficients, def:coefficient_data, l:dual_axioms, l:simplicial_from_semisimplicial}
\emph{(Blueprint.)} The paper proves this in \cref{s:proof}, after recasting the statement in \cref{s:reformulation}.
The formal proof combines its coefficient form (\cref{t:main_coefficients}) with the correspondence between
constructions and their coefficients (\cref{def:coefficient_data}) and the translations of the axioms
(\cref{l:dual_axioms} and \cref{l:simplicial_from_semisimplicial}).
\end{proof}""")
out.append(s)

# ------------------------------------------------------------------ s:reformulation
s = load("reformulation")
s = sub(s, "\\begin{equation*}\\label{eq:cup-i_dually}", "\\begin{equation*}")
s = sub(s, r"""\[
\begin{tikzcd}[column sep=small,row sep=0]
	\triangle \colon &[-15pt] W \rar & \Hom(C, C^{\ot 2}) \\
	& e_i \rar[maps to] & \triangle_i.
\end{tikzcd}
\]""", r"""\[
\triangle \colon W \to \Hom(C, C^{\ot 2}), \qquad e_i \mapsto \triangle_i.
\]""")
s = sub(s, r"""	\[
	\begin{tikzcd}[column sep=small,row sep=0]
		\Psi \colon &[-19] \P_{n-m}^n \rar & \simplex^n_m \\
		& U \rar[mapsto] & d_U [n]
	\end{tikzcd}
	\]""", r"""	\[
	\Psi \colon \P_{n-m}^n \to \simplex^n_m, \qquad U \mapsto d_U [n]
	\]""")
s = sub(s, "\\begin{lemma}\\label{l:simplicial_from_semisimplicial}\n",
        "\\begin{lemma}\\label{l:simplicial_from_semisimplicial}\n"
        + l("IsSimplicial", "codegeneracy", "codegeneracyPush", "isSimplicial_of_isSimplicial_toFamily",
            "isSimplicial_toFamily_of_isSimplicial", "isSimplicial_iff")
        + "\\leanok\n\\uses{def:cup_i_construction, def:coefficient_data}\n")
s = sub(s, "for all $i,n\\in\\N$ and each codegeneracy map $\\sigma_j \\colon [n] \\to [n-1]$.\n\\end{lemma}",
        "for all $i,n\\in\\N$ and each codegeneracy map $\\sigma_j \\colon [n] \\to [n-1]$.\n"
        r"""\formalnote{The criterion is the definition \texttt{IsSimplicial} of the coefficient form, and the lemma is \texttt{isSimplicial\_iff}. The direction ``if'', the one used for the main theorem, is \texttt{isSimplicial\_of\_isSimplicial\_toFamily}; the direction ``only if'' is \texttt{isSimplicial\_toFamily\_of\_isSimplicial} (\texttt{Supplements.lean}), which nothing else uses.}
\end{lemma}

\begin{proof}
\leanok
\uses{def:bridge}
\emph{(Blueprint.)} The direction ``only if'' is the computation before the lemma. The formal proof reads it on cochains: the coefficient of $V \ot W$ in $\chains(\sigma_j)^{\ot 2} \triangle_i[n+1]$ is the value of the product $\cup_i$ of the cochains dual to $d_V[n]$ and $d_W[n]$ on the degenerate simplex $s_j[n]$ of the simplicial set $\simplex^n$, and these two cochains are normalized. For the direction ``if'', the value of $\alpha \cup_i \beta$ on a degenerate simplex $s_j y$ is the pairing of $\chains(\sigma_j)^{\ot 2} \triangle_i[n+1]$ with the terms of $(\alpha \cup_i \beta)(y)$, for normalized $\alpha$ and $\beta$.
\end{proof}""")
s = sub(s, "\\begin{lemma}\\label{st:chains_functor_equivalence}\n",
        "\\begin{lemma}\\label{st:chains_functor_equivalence}\n"
        + l("SemiSimplexCategory.homEquivFinset", "SemiSSet.stdSimplex.deletedFace",
            "SemiSSet.stdSimplex.deletedFace_injective", "SemiSSet.stdSimplex.exists_eq_deletedFace",
            "SemiSSet.δ_deletedFace") + "\n")
s = sub(s, "with normalized chains, on the simplex category.\n\\end{lemma}",
        "with normalized chains, on the simplex category.\n"
        "\\formalnote{The chain complexes $\\cP(\\simplex^n)$ and $\\chains(\\simplex^n)$ are not built. What is "
        "formalized is the bijection $\\Psi$ on simplices, through subsets of retained vertices, and the face relation "
        "$d_j(d_U x) = d_{\\{v\\} \\union U}\\, x$ behind $\\bd d_U[n] = d_{\\bd U}[n]$. The statement is therefore not "
        "marked as formalized.}\n\\end{lemma}")
s = wrap(s, "By combining \\cref{ss:naturality} and \\cref{ss:equivalence_of_functors}",
         "for the coefficient of $V \\ot W$ in $\\zeta$.", "definition",
         "\\label{def:coefficient_data}\n" + l("DeletedVertices", "TensorChain", "tensor", "Family", "IsCupIConstruction",
             "Family.prev", "Family.onBoundary", "transpose", "symmetrize", "twist", "tensorBoundary", "faceSum",
             "IsNonzero", "IsIrreducible", "IsFree", "toFamily", "ofFamily", "isCupIConstruction_toFamily", "toFamily_ofFamily", "ofFamily_toFamily",
             "CupIConstruction.ext_of_eq_on_stdSimplex", "isNonzero_iff", "isIsomorphic_iff",
             "CupIConstruction.IsIsomorphic.isSimplicial")
         + "\\leanok\n\\uses{def:cup_i_construction, def:nonzero, st:chains_functor_equivalence}\n",
         "coefficient form")
s = sub(s, "for the coefficient of $V \\ot W$ in $\\zeta$.\n\\end{definition}",
        "for the coefficient of $V \\ot W$ in $\\zeta$.\n"
        "\\formalnote{A coefficient family \\texttt{Family} records each $\\triangle_i[n]$ by its coefficients; "
        "\\texttt{IsCupIConstruction} is the degree condition and the identity $\\bd \\triangle_i[n] + \\triangle_i \\bd [n] "
        "= (1+T)\\triangle_{i-1}[n]$. The correspondence of \\cref{ss:naturality} is \\texttt{toFamily} and \\texttt{ofFamily}, "
        "which are inverse; non-zero and isomorphic constructions correspond to non-zero families and twists of "
        "families.}\n\\end{definition}")
s = sub(s, "\\begin{lemma}\\label{l:dual_axioms}\n",
        "\\begin{lemma}\\label{l:dual_axioms}\n" + l("isIrreducible_iff", "isFree_iff")
        + "\\leanok\n\\uses{def:axioms, def:coefficient_data}\n")
s = sub(s, "\\begin{proof}\n\tBy \\cref{st:chains_functor_equivalence} the faces of $[n]$ are pairwise distinct",
        "\\begin{proof}\n\\leanok\n\\uses{st:chains_functor_equivalence}\n\tBy \\cref{st:chains_functor_equivalence} the faces of $[n]$ are pairwise distinct")
out.append(s)

# ------------------------------------------------------------------ existence
s = load("existence")
s = wrap(s, "For any $U = \\set{u_1 < \\dots < u_{n-i}} \\in \\rP^n_{n-i}$ the \\defn{index function}", "For $i>n$, set $\\canonical_i[n]=0$.",
         "definition", "\\label{def:canonical}\n" + l("position", "indexParity", "parityPart", "canonical")
         + "\\leanok\n\\uses{def:coefficient_data}\n", "canonical construction")
s = sub(s, "these elements define a semi-simplicial \\mbox{cup-$i$} construction.\n",
        "these elements define a semi-simplicial \\mbox{cup-$i$} construction.\n"
        "\\formalnote{The formalization proves this directly; see \\cref{lem:canonical_identity}.}\n")
s = sub(s, "\\begin{theorem}\\label{t:existence}\n",
        "\\begin{theorem}\\label{t:existence}\n" + l("isNonzero_canonical", "isIrreducible_canonical", "isFree_canonical",
            "isSimplicial_canonical") + "\\leanok\n\\uses{def:canonical, def:nonzero, def:axioms, def:cup_i_construction}\n")
s = sub(s, "\\begin{proof}\n\tIt is clearly non-zero", "\\begin{proof}\n\\leanok\n\\uses{l:dual_axioms, l:simplicial_from_semisimplicial}\n\tIt is clearly non-zero")
out.append(s)

# ------------------------------------------------------------------ irreducible
s = load("irreducible")
s = wrap(s, "The exterior algebra is a Hopf algebra", "partition chains are fixed by $T$.", "definition",
         "\\label{def:partition_chain}\n" + l("augmentedBoundary", "partitionChain", "partitionChain_apply",
             "transpose_partitionChain") + "\\leanok\n\\uses{def:coefficient_data}\n", "partition chain")
s = sub(s, "partition chains are fixed by $T$.\n\\end{definition}",
        "partition chains are fixed by $T$.\n"
        "\\formalnote{The exterior algebra is not formalized: \\texttt{partitionChain U} is the sum of the $V \\ot W$ with "
        "$V \\union W = U$ and $V \\cap W = \\emptyset$, and \\texttt{augmentedBoundary} is the boundary of "
        "$\\widehat{\\cP}(\\simplex^n)^{\\ot 2}$, given by its coefficients.}\n\\end{definition}")
s = sub(s, "\\begin{lemma}\\label{c:boundary_partition_chain}\n",
        "\\begin{lemma}\\label{c:boundary_partition_chain}\n" + l("augmentedBoundary_partitionChain",
            "tensorBoundary_partitionChain_of_card_lt") + "\\leanok\n\\uses{def:partition_chain}\n")
s = sub(s, "\\begin{proof}\n\tThe differential of $\\widehat{\\cP}(\\simplex^n)^{\\ot 2}$",
        "\\begin{proof}\n\\leanok\n\tThe differential of $\\widehat{\\cP}(\\simplex^n)^{\\ot 2}$")
s = wrap(s, "A basis element $x_V \\ot x_W \\in \\widehat{\\cP}(\\simplex^n)^{\\ot 2}$ is said to be \\defn{irreducible}",
         "are irreducible in this sense for all $i,n \\in \\N$.", "definition",
         "\\label{def:irreducible_chain}\n" + l("IsIrreducibleChain", "reduciblePart", "reduciblePart_eq_zero_iff")
         + "\\leanok\n\\uses{def:coefficient_data, def:axioms}\n", "irreducible chains")
s = sub(s, "\\begin{theorem}\\label{st:augmented_partition_subcomplex}\n",
        "\\begin{theorem}\\label{st:augmented_partition_subcomplex}\n" + l("reduciblePart_augmentedBoundary_eq_zero_iff",
            "reduciblePart_tensorBoundary_eq", "exists_eq_sum_partitionChain")
        + "\\leanok\n\\uses{def:partition_chain, def:irreducible_chain}\n")
s = sub(s, "the irreducible subspace of $\\widehat{\\cP}(\\simplex^n)^{\\ot 2}$.\n\\end{theorem}",
        "the irreducible subspace of $\\widehat{\\cP}(\\simplex^n)^{\\ot 2}$.\n"
        "\\formalnote{Formalized in the form used later: an irreducible chain $\\zeta$ satisfies "
        "$\\pired(\\bd\\zeta) = 0$ if and only if it is a sum of partition chains "
        "(\\texttt{reduciblePart\\_augmentedBoundary\\_eq\\_zero\\_iff}). The two consequences for the ordinary complex "
        "stated after the proof are \\texttt{reduciblePart\\_tensorBoundary\\_eq} (without the irreducibility "
        "assumption, which is not needed) and \\texttt{exists\\_eq\\_sum\\_partitionChain}.}\n\\end{theorem}")
s = sub(s, "\\begin{proof}\n\tLet $I$ be the irreducible subspace",
        "\\begin{proof}\n\\leanok\n\\uses{c:boundary_partition_chain}\n\tLet $I$ be the irreducible subspace")
s = sub(s, "\\begin{theorem}\\label{t:irreducible_implies_simplicial}\n",
        "\\begin{theorem}\\label{t:irreducible_implies_simplicial}\n" + l("isSimplicial_of_isIrreducible",
            "CupIConstruction.IsIrreducible.isSimplicial") + "\\leanok\n\\uses{def:cup_i_construction, def:axioms}\n")
s = sub(s, "Every irreducible semi-simplicial \\mbox{cup-$i$} construction is simplicial.\n\\end{theorem}",
        "Every irreducible semi-simplicial \\mbox{cup-$i$} construction is simplicial.\n"
        r"""\formalnote{Proved in coefficient form (\texttt{isSimplicial\_of\_isIrreducible}, in \texttt{IrreducibleSimplicial.lean}): an irreducible family satisfying the cup-$i$ identity satisfies the codegeneracy criterion of \cref{l:simplicial_from_semisimplicial}. The statement as written here follows by \cref{l:dual_axioms} and \cref{l:simplicial_from_semisimplicial} (\texttt{CupIConstruction.IsIrreducible.isSimplicial}, in \texttt{Supplements.lean}). Nothing depends on it. The identities """
        "\\eqref{eq:coefficient-comparison} and \\eqref{eq:swap} are \\texttt{coefficient\\_comparison} and "
        "\\texttt{apply\\_swapAdjacent}.}\n\\end{theorem}")
s = sub(s, "\\begin{proof}\n\tLet $\\triangle$ be an irreducible semi-simplicial",
        "\\begin{proof}\n\\leanok\n\\uses{l:simplicial_from_semisimplicial, l:dual_axioms, def:coefficient_data, def:irreducible_chain, st:augmented_partition_subcomplex}\n\tLet $\\triangle$ be an irreducible semi-simplicial")
out.append(s)

# ------------------------------------------------------------------ freeness
s = load("freeness")
s = sub(s, "\\begin{lemma}\\label{l:freeness}\n", "\\begin{lemma}\\label{l:freeness}\n" + l("existsUnique_eq_sum_twist")
        + "\\leanok\n\\uses{def:axioms, def:coefficient_data}\n")
s = sub(s, "\\begin{proof}\n\tFreeness, as expressed in", "\\begin{proof}\n\\leanok\n\\uses{l:dual_axioms}\n\tFreeness, as expressed in")
s = sub(s, "\\begin{corollary}\\label{c:free_zero}\n", "\\begin{corollary}\\label{c:free_zero}\n"
        + l("eq_zero_of_symmetrize_eq_zero") + "\\leanok\n\\uses{def:axioms}\n")
s = sub(s, "If $(1+T)\\,\\triangle_i[n] = 0$, then $\\triangle_i[n] = 0$.\n\\end{corollary}",
        "If $(1+T)\\,\\triangle_i[n] = 0$, then $\\triangle_i[n] = 0$.\n\\end{corollary}\n\n"
        "\\begin{proof}\n\\leanok\n\\uses{l:freeness}\n\\emph{(Blueprint.)} \\cref{l:freeness} with $\\Lambda = \\emptyset$, "
        "as in the paragraph before \\cref{c:free_zero}.\n\\end{proof}")
s = sub(s, "\\begin{corollary}\\label{c:free_xi}\n", "\\begin{corollary}\\label{c:free_xi}\n"
        + l("exists_eq_sum_twist_parityPart", "paritySplit_injective", "paritySplit_swap_ne")
        + "\\leanok\n\\uses{def:axioms, def:canonical}\n")
s = sub(s, "where $\\barxi$ denotes the complement of $\\xi$.\n\\end{corollary}",
        "where $\\barxi$ denotes the complement of $\\xi$.\n"
        "\\formalnote{Stated for $i < n$. For $i > n$ the paper's $\\P^n_{n-i}$ is empty, whereas with natural-number "
        "subtraction $n - i = 0$ and $\\P^n_0 = \\set{\\emptyset}$ would contribute the symmetric element "
        "$\\emptyset \\ot \\emptyset$; that case is not needed, since $\\triangle_i[n] = 0$ for $i > n$.}\n\\end{corollary}\n\n"
        "\\begin{proof}\n\\leanok\n\\uses{l:freeness}\n\\emph{(Blueprint.)} \\cref{l:freeness} with the basis elements "
        "$U^0 \\ot U^1$, as in the paragraph before \\cref{c:free_zero}.\n\\end{proof}")
out.append(s)

# ------------------------------------------------------------------ proof
s = load("proof")
old = r"""For the rest of this section we let $\triangle$ be one such construction.

Our goal is to prove that for every $i\in\N$ there is $\varepsilon_i\in\set{0,1}$ such that
\[
\triangle_i[n]=T^{\varepsilon_i}\canonical_i[n]
\]
for every $n\in\N$.
We will do so in three stages \(i \geq n\), \(i = n - 1\), and \(i \leq n-2\)."""
new = r"""For the rest of this section we let $\triangle$ be one such construction.

\begin{utheorem}[Classification]\label{t:classification}
""" + l("classification", "eq_twist_epsilon", "eq_canonical_of_le", "sub_diag") + r"""\leanok
\uses{def:canonical, def:nonzero, def:axioms, def:coefficient_data}
Our goal is to prove that for every $i\in\N$ there is $\varepsilon_i\in\set{0,1}$ such that
\[
\triangle_i[n]=T^{\varepsilon_i}\canonical_i[n]
\]
for every $n\in\N$.
\formalnote{\texttt{classification}, in coefficient form. The three stages are \texttt{eq\_canonical\_of\_le} ($i \geq n$), \texttt{sub\_diag} ($i = n-1$) and \texttt{eq\_twist\_epsilon} (all $i$, $n$).}
\end{utheorem}

\begin{proof}
\leanok
\uses{c:free_zero, c:free_xi, st:augmented_partition_subcomplex, c:boundary_partition_chain, def:partition_chain, def:irreducible_chain}
We will do so in three stages \(i \geq n\), \(i = n - 1\), and \(i \leq n-2\) (\cref{ss:i_geq_n}, \cref{ss:i_equals_n_minus_1} and \cref{ss:proof}).
\end{proof}"""
s = sub(s, old, new)
out.append(s)

# ------------------------------------------------------------------ examples
s = load("examples")
old = r"""In this section we show that the axioms of our main theorem are independent: for each of them we exhibit a semi-simplicial \mbox{cup-$i$} construction satisfying the other two that is not isomorphic to the canonical one.
All examples are in fact simplicial."""
new = r"""\begin{utheorem}[Independence of the axioms]\label{t:independence}
""" + l("IndependenceOfAxioms", "independence_of_axioms", "UniquenessFailsWithoutEachAxiom",
        "uniqueness_fails_without_each_axiom") + r"""\leanok
\uses{t:main, def:nonzero, def:axioms, def:cup_i_construction}
In this section we show that the axioms of our main theorem are independent: for each of them we exhibit a semi-simplicial \mbox{cup-$i$} construction satisfying the other two that is not isomorphic to the canonical one.
All examples are in fact simplicial.
\formalnote{Proved with the help of \texttt{native\_decide} for the finite computations of \cref{ss:removing_irreducible}; see the note there.}
\end{utheorem}

\begin{proof}
\leanok
\uses{t:existence, st:transposing, l:dual_axioms, l:simplicial_from_semisimplicial, def:coefficient_data, def:canonical}
\emph{(Blueprint.)} See the three sections below.
\end{proof}"""
s = sub(s, old, new)
s = sub(s, "\\section{Removing irreducible}", "\\section{Removing irreducible}\\label{ss:removing_irreducible}")
s = sub(s, "\\begin{lemma}\\label{st:transposing}\n", "\\begin{lemma}\\label{st:transposing}\n"
        + l("transposing", "isCupIConstruction_transposing") + "\\leanok\n\\uses{def:coefficient_data}\n")
s = sub(s, "is a semi-simplicial \\mbox{cup-$i$} construction.\n\\end{lemma}",
        "is a semi-simplicial \\mbox{cup-$i$} construction.\n"
        "\\formalnote{In \\texttt{transposing} the index $i_0$ is given as $k + 1$, which encodes $i_0 > 0$.}\n\\end{lemma}")
s = sub(s, "\\begin{proof}\n\tWe need to verify that for all $i$ and $n$ the identity",
        "\\begin{proof}\n\\leanok\n\tWe need to verify that for all $i$ and $n$ the identity")
s = sub(s, "\tIf $i<i_0-1$ the identity on $\\widetilde\\triangle$ reduces to that for $\\triangle$ for all values of $n$.\n\\end{proof}",
        "\tIf $i<i_0-1$ the identity on $\\widetilde\\triangle$ reduces to that for $\\triangle$ for all values of $n$.\n"
        "\\formalnote{The formal proof is reorganized: with $(dg)_i[n] = \\bd g_i[n] + g_i\\bd[n] + (1+T)g_{i-1}[n]$ one "
        "has $d(dg) = 0$, and $\\widetilde\\triangle = \\triangle + dg$ for the $g$ concentrated in "
        "$g_{i_0-1}[n_0] = \\triangle_{i_0}[n_0]$; the five cases above are the components of this identity.}\n\\end{proof}")
s = sub(s, "\\medskip\\noindent\nThe construction is non-zero",
        "\\formalnote{The ComCH computations are reproduced in Lean, in "
        "\\texttt{LeanAxiomatic/Examples/NonIrreducible.lean}, by six lemmas proved with \\texttt{native\\_decide}, "
        "which evaluates a decidable statement with compiled code instead of the kernel and records an extra axiom: "
        "that $\\{2\\} \\ot \\{2,3\\}$ is a summand of $\\widetilde\\triangle_0[3]$ "
        "(\\texttt{transposedCanonical\\_zero\\_three\\_apply}); that neither $\\widetilde\\triangle_0[3]$ nor "
        "$\\widetilde\\triangle_0[4]$ contains a summand together with its transposition "
        "(\\texttt{isFree\\_transposedCanonical\\_zero\\_three}, \\texttt{isFree\\_transposedCanonical\\_zero\\_four}); and "
        "that $\\widetilde\\triangle_1[3]$, $\\widetilde\\triangle_0[3]$, $\\widetilde\\triangle_0[4]$ are annihilated by every "
        "$\\cP(\\sigma_j)^{\\ot 2}$ (\\texttt{codegeneracyPush\\_transposedCanonical}); and that the two chains "
        "displayed above are the components $\\widetilde\\triangle_0[3]$ and $\\widetilde\\triangle_0[4]$ "
        "(\\texttt{transposedCanonical\\_zero\\_three\\_eq}, \\texttt{transposedCanonical\\_zero\\_four\\_eq}). "
        "The independence of the axioms (\\cref{t:independence}) depends on the first four; nothing depends on the "
        "last two; the main theorem depends on none.}\n\n"
        "\\medskip\\noindent\nThe construction is non-zero")
out.append(s)

# ------------------------------------------------------------------ others, operads
s = load("others")
s = sub(s, "\\begin{theorem*}\\label{t:steenrod cup-i}\n", "\\begin{utheorem}\\label{t:steenrod cup-i}\n\\uses{t:main}\n")
s = sub(s, "\tSteenrod's \\mbox{cup-$i$} construction agrees with the canonical one.\n\\end{theorem*}",
        "\tSteenrod's \\mbox{cup-$i$} construction agrees with the canonical one.\n\\formalnote{Not formalized.}\n\\end{utheorem}")
s = sub(s, "\\begin{proof}\n\tWe will first use our main result", "\\begin{proof}\n\\uses{t:main, def:canonical, def:coefficient_data}\n\tWe will first use our main result")
s = sub(s, "\\begin{theorem*}\n\tReal's", "\\begin{utheorem}\\label{t:real cup-i}\n\\uses{t:main}\n\tReal's")
s = sub(s, "\tReal's \\mbox{cup-$i$} construction agrees with the canonical one.\n\\end{theorem*}",
        "\tReal's \\mbox{cup-$i$} construction agrees with the canonical one.\n\\formalnote{Not formalized.}\n\\end{utheorem}")
s = sub(s, "\\begin{proof}\n\tWe will use our main theorem", "\\begin{proof}\n\\uses{t:main, def:canonical, def:coefficient_data}\n\tWe will use our main theorem")
out.append(s)
s = load("operads")
s = sub(s, "\\begin{lemma}\n\tSteenrod's construction admits", "\\begin{lemma}\\label{l:steenrod_recursive}\n\tSteenrod's construction admits")
s = sub(s, "\\end{equation}\n\\end{lemma}", "\\end{equation}\n\\formalnote{Not formalized.}\n\\end{lemma}")
out.append(s)

# ------------------------------------------------------------------ formalization chapter
out.append("\\input{formalization}\n")
out.append("\\input{bibliography}\n")

header = r"""% Blueprint content, built by blueprint/tools/build_content.py from the paper's
% sections (sec/*.tex) at commit
%   COMMIT
% of https://github.com/ammedmar/axiomatic. Do not edit this file: edit the
% script and run it again.
%
% The text, labels and numbering are the paper's, with these changes:
% * the paper's sections are chapters and its subsections are sections;
% * commented-out drafts are removed;
% * tikz-cd diagrams, which the web version cannot render, are written with
%   arrows and arrays;
% * paragraphs that define notions are wrapped in definition environments, the
%   main theorem is a theorem environment (t:main), the classification of
%   Section 7 and the independence of Section 8 are theorems
%   (t:classification, t:independence); these are numbered by letters
%   (Definition 2.A) so that the paper's numbers are unchanged;
% * \lean, \leanok, \uses and formalization notes (\formalnote) are added;
% * equation labels containing "_" are written with "-", since plasTeX cannot
%   read "_" in a label inside math; the label eq:cup-i_dually of an
%   unnumbered display, never referenced, is removed;
% * the last chapter, "Notes on the formalization", has no counterpart in the
%   paper.
% Labels added by the blueprint: def:*, t:main, t:classification,
% t:independence, t:main_coefficients, lem:canonical_identity, lem:aut_W,
% lem:w_structure, lem:iso_aut_W, s:existence, s:formalization, ss:w_packaging,
% ss:removing_irreducible, t:real cup-i, l:steenrod_recursive.

"""
body = "\n\n".join(x.strip() + "\n" for x in out)
# plasTeX reads a \label containing "_" inside math as a fragment, not a string,
# so equation labels with "_" are written with "-" (label and references).
for lab in sorted(set(re.findall(r"\\label\{(eq:[^}]*_[^}]*)\}", body))):
    body = body.replace("{" + lab + "}", "{" + lab.replace("_", "-") + "}")
open(OUT, "w").write(header.replace("COMMIT", COMMIT) + body)
print("ok")
