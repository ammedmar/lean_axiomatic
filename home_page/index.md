---
usemathjax: true
---

This site presents the Lean 4 formalization of the paper *An axiomatic
characterization of Steenrod's cup-i products* by Anibal M. Medina-Mardones.

{% if site.data.release.tag %}
**Release `{{ site.data.release.tag }}`**, built from commit
[`{{ site.data.release.commit | slice: 0, 7 }}`]({{ site.github.repository_url }}/tree/{{ site.data.release.tag }})
of the [repository]({{ site.github.repository_url }}). It certifies the
statements of the paper at the tag `{{ site.data.release.tag }}` of the
[paper's repository](https://github.com/ammedmar/axiomatic). Everything on this
site (blueprint, pdf, documentation) was built from that commit.
{% elsif site.data.release.commit %}
**Unreleased version**, built from commit
`{{ site.data.release.commit | slice: 0, 7 }}` of the
[repository]({{ site.github.repository_url }}).
{% else %}
**Local build** of the [repository]({{ site.github.repository_url }}).
{% endif %}

## What is formalized

* **The main theorem**: up to isomorphism there is only one non-zero,
  irreducible and free semi-simplicial cup-i construction, and it is
  simplicial. Lean checks that the proof depends only on its three standard
  axioms.
* **The independence of the axioms**: no axiom can be removed from the main
  theorem. Six finite computations in this part are evaluated by Lean's
  compiler (`native_decide`) rather than by its kernel.

The comparison with other constructions (the paper's last sections) is not
formalized. The
[release notes]({{ site.github.repository_url }}/blob/{{ site.data.release.tag | default: site.data.release.commit | default: "main" }}/RELEASE_NOTES.md)
say precisely what is and is not certified, and the
[README]({{ site.github.repository_url }}/blob/{{ site.data.release.tag | default: site.data.release.commit | default: "main" }}/README.md)
explains how the claims about axioms are enforced by the machine.

## Contents

* [Blueprint]({{ site.url }}/blueprint/): the paper's text, with each
  formalized statement next to its Lean counterpart ([pdf]({{ site.url }}/blueprint.pdf),
  [dependency graph]({{ site.url }}/blueprint/dep_graph_document.html)).
* [Documentation]({{ site.url }}/docs/): every Lean declaration of the
  formalization, with links to its source.
* [Source code]({{ site.github.repository_url }}) and the
  [paper's source](https://github.com/ammedmar/axiomatic).
