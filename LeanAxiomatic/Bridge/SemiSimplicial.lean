import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Finset.Sort

/-!
# Semi-simplicial objects and semi-simplicial sets

A semi-simplicial object in a category `C` is a contravariant functor from
`SemiSimplexCategory` to `C`, in the same way as a simplicial object is a
contravariant functor from `SimplexCategory`. A semi-simplicial set is a
semi-simplicial object in `Type u`.

This file is self-contained (it depends on Mathlib only) and follows the
conventions of `Mathlib.AlgebraicTopology.SimplicialObject.Basic` and
`Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex`, so that it can be
proposed for inclusion in Mathlib. It provides:

* `SemiSimplexCategory.δ i`, the coface `⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ` skipping `i`, and its
  compatibility with `SimplexCategory.δ` under `SemiSimplexCategory.toSimplexCategory`;
* `SemiSimplexCategory.homEquivFinset`, identifying morphisms `⦋m⦌ₛ ⟶ ⦋n⦌ₛ`
  with subsets of `Fin (n + 1)` of cardinality `m + 1` (the image), and the
  morphism `SemiSimplexCategory.homOfFinset S h` attached to such a subset;
* `SemiSimplicialObject C`, its face maps `X.δ i` and `X.face S h`, and the
  restriction functor `SimplicialObject.toSemiSimplicialObject`;
* `SemiSSet`, the standard semi-simplices `SemiSSet.stdSimplex` (notation `Δₛ[n]`),
  and the Yoneda bijection `SemiSSet.yonedaEquiv`.

## Notation

`X _⦋n⦌ₛ` denotes the object of `n`-simplices `X.obj (op ⦋n⦌ₛ)`; it is enabled
by `open Simplicial`.
-/

universe v u

open CategoryTheory Opposite

open scoped Simplicial

namespace SemiSimplexCategory

/-- The `i`-th coface `⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ`, the order embedding skipping `i`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  homEquiv.symm (Fin.succAboveOrderEmb i)

@[simp]
lemma homEquiv_δ {n : ℕ} (i : Fin (n + 2)) : homEquiv (δ i) = Fin.succAboveOrderEmb i :=
  homEquiv.apply_symm_apply _

/-- The coface `δ i` of the semi-simplex category maps to the coface `δ i` of the
simplex category. -/
lemma toSimplexCategory_map_δ {n : ℕ} (i : Fin (n + 2)) :
    toSimplexCategory.map (δ i) = SimplexCategory.δ i := by
  sorry

/-- The morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` whose image is the subset `S` of cardinality `m + 1`. -/
def homOfFinset {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (S.orderEmbOfFin h)

@[simp]
lemma homEquiv_homOfFinset {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) :
    homEquiv (homOfFinset S h) = S.orderEmbOfFin h :=
  homEquiv.apply_symm_apply _

/-- The image of a morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ`, a subset of `Fin (n + 1)` of cardinality `m + 1`. -/
def image {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Finset (Fin (n + 1)) :=
  Finset.univ.map (homEquiv f).toEmbedding

@[simp]
lemma mem_image {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (j : Fin (n + 1)) :
    j ∈ image f ↔ ∃ i, homEquiv f i = j := by
  simp [image]

@[simp]
lemma card_image {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (image f).card = m + 1 := by
  simp [image]

/-- A morphism is determined by its image, and every subset of the right
cardinality is an image: morphisms `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` correspond to subsets of
`Fin (n + 1)` of cardinality `m + 1`. -/
def homEquivFinset {m n : ℕ} : (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) ≃ {S : Finset (Fin (n + 1)) // S.card = m + 1} where
  toFun f := ⟨image f, card_image f⟩
  invFun S := homOfFinset S.1 S.2
  left_inv f := by
    apply hom_ext
    rw [homEquiv_homOfFinset]
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact (mem_image f _).mpr ⟨i, rfl⟩
  right_inv S := by
    ext j
    simp only [mem_image, homEquiv_homOfFinset]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S.1 S.2 i
    · intro hj
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S.1 S.2] at hj
      exact hj

@[simp]
lemma image_homOfFinset {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) :
    image (homOfFinset S h) = S :=
  congrArg Subtype.val (homEquivFinset.right_inv ⟨S, h⟩)

/-- The image of the coface `δ i` is the complement of `{i}`. -/
lemma image_δ {n : ℕ} (i : Fin (n + 2)) : image (δ i) = Finset.univ.erase i := by
  sorry

end SemiSimplexCategory

namespace CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- The category of semi-simplicial objects valued in a category `C`: contravariant
functors from `SemiSimplexCategory` to `C`. -/
abbrev SemiSimplicialObject :=
  SemiSimplexCategoryᵒᵖ ⥤ C

namespace SemiSimplicialObject

set_option quotPrecheck false in
/-- `X _⦋n⦌ₛ` denotes the `n`-th term of the semi-simplicial object `X`. -/
scoped[Simplicial]
  notation3:1000 X " _⦋" n "⦌ₛ" =>
    (X : CategoryTheory.SemiSimplicialObject _).obj (Opposite.op (SemiSimplexCategory.mk n))

variable {C} (X : SemiSimplicialObject C)

/-- The face map `d_i : X _⦋n + 1⦌ₛ ⟶ X _⦋n⦌ₛ`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : X _⦋n + 1⦌ₛ ⟶ X _⦋n⦌ₛ :=
  X.map (SemiSimplexCategory.δ i).op

/-- The face map attached to a subset `S` of `Fin (n + 1)` of cardinality `m + 1`: the
image under `X` of the morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ` with image `S`. On a simplex `x` it gives
the face of `x` spanned by the vertices in `S`. -/
def face {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) : X _⦋n⦌ₛ ⟶ X _⦋m⦌ₛ :=
  X.map (SemiSimplexCategory.homOfFinset S h).op

/-- The face along the full set is the identity. -/
lemma face_univ {n : ℕ} (h : (Finset.univ : Finset (Fin (n + 1))).card = n + 1) :
    X.face Finset.univ h = 𝟙 _ := by
  sorry

/-- Faces compose: the face spanned by `T` of the face spanned by `S` is the face
spanned by the image of `T` in `S`. -/
lemma face_face {k m n : ℕ} (S : Finset (Fin (n + 1))) (hS : S.card = m + 1)
    (T : Finset (Fin (m + 1))) (hT : T.card = k + 1) :
    X.face S hS ≫ X.face T hT =
      X.face (T.map (S.orderEmbOfFin hS).toEmbedding) (by simp [hT]) := by
  sorry

variable {X} {Y : SemiSimplicialObject C}

/-- Maps of semi-simplicial objects commute with faces. -/
lemma face_naturality (f : X ⟶ Y) {m n : ℕ} (S : Finset (Fin (n + 1))) (h : S.card = m + 1) :
    X.face S h ≫ f.app _ = f.app _ ≫ Y.face S h :=
  f.naturality _

end SemiSimplicialObject

/-- The underlying semi-simplicial object of a simplicial object, obtained by restricting
along `SemiSimplexCategory.toSimplexCategory`. -/
def SimplicialObject.toSemiSimplicialObject : SimplicialObject C ⥤ SemiSimplicialObject C where
  obj X := SemiSimplexCategory.toSimplexCategory.op ⋙ X
  map f := Functor.whiskerLeft _ f

@[simp]
lemma SimplicialObject.toSemiSimplicialObject_obj (X : SimplicialObject C) :
    (SimplicialObject.toSemiSimplicialObject C).obj X =
      SemiSimplexCategory.toSimplexCategory.op ⋙ X :=
  rfl

/-- The face maps of the underlying semi-simplicial object are those of the simplicial
object. -/
lemma SimplicialObject.toSemiSimplicialObject_δ (X : SimplicialObject C) {n : ℕ}
    (i : Fin (n + 2)) :
    SemiSimplicialObject.δ (SemiSimplexCategory.toSimplexCategory.op ⋙ X) i = X.δ i := by
  sorry

end CategoryTheory

/-- The category of semi-simplicial sets: contravariant functors from
`SemiSimplexCategory` to `Type u`. -/
abbrev SemiSSet : Type (u + 1) :=
  CategoryTheory.SemiSimplicialObject (Type u)

/-- The underlying semi-simplicial set of a simplicial set, obtained by forgetting the
degeneracy maps (restriction along `SemiSimplexCategory.toSimplexCategory`). This is
`SimplicialObject.toSemiSimplicialObject` on objects, as an abbreviation so that
`X.toSemiSSet _⦋n⦌ₛ` is definitionally `X _⦋n⦌`. -/
abbrev SSet.toSemiSSet (X : SSet.{u}) : SemiSSet.{u} :=
  SemiSimplexCategory.toSimplexCategory.op ⋙ X

namespace SemiSSet

/-- The functor `SemiSimplexCategory ⥤ SemiSSet` sending `⦋n⦌ₛ` to the standard
semi-simplex `Δₛ[n]`, essentially the Yoneda embedding. -/
def stdSimplex : SemiSimplexCategory ⥤ SemiSSet.{u} :=
  uliftYoneda

@[inherit_doc SemiSSet.stdSimplex]
scoped[Simplicial] notation3 "Δₛ[" n "]" => SemiSSet.stdSimplex.obj (SemiSimplexCategory.mk n)

/-- Simplices of the standard semi-simplex identify to morphisms in `SemiSimplexCategory`:
an `m`-simplex of `Δₛ[n]` is a morphism `⦋m⦌ₛ ⟶ ⦋n⦌ₛ`, that is, by
`SemiSimplexCategory.homEquivFinset`, a subset of `Fin (n + 1)` with `m + 1` elements. -/
def stdSimplex.objEquiv {n : SemiSimplexCategory} {m : SemiSimplexCategoryᵒᵖ} :
    (stdSimplex.{u}.obj n).obj m ≃ (m.unop ⟶ n) :=
  Equiv.ulift.{u, 0}

/-- The canonical bijection `(Δₛ[n] ⟶ X) ≃ X _⦋n⦌ₛ`: a map from the standard
`n`-semi-simplex is determined by the image of its top simplex. -/
def yonedaEquiv {X : SemiSSet.{u}} {n : SemiSimplexCategory} :
    (stdSimplex.obj n ⟶ X) ≃ X.obj (op n) :=
  uliftYonedaEquiv

/-- The top simplex `[n]` of `Δₛ[n]`, the identity of `⦋n⦌ₛ`. -/
def stdSimplex.top (n : ℕ) : Δₛ[n] _⦋n⦌ₛ :=
  stdSimplex.objEquiv.symm (𝟙 _)

/-- Yoneda, pointwise: the map `Δₛ[n] ⟶ X` classifying `x` sends the top simplex to `x`. -/
@[simp]
lemma yonedaEquiv_symm_app_top {X : SemiSSet.{u}} {n : ℕ} (x : X _⦋n⦌ₛ) :
    (yonedaEquiv.symm x).app _ (stdSimplex.top n) = x := by
  sorry

/-- Yoneda, pointwise: the map classifying `x` sends the simplex `f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ`
of `Δₛ[n]` to the face `X.map f.op x` of `x`. -/
lemma yonedaEquiv_symm_app {X : SemiSSet.{u}} {m n : ℕ} (x : X _⦋n⦌ₛ) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (yonedaEquiv.symm x).app _ (stdSimplex.objEquiv.symm f) = X.map f.op x := by
  sorry

/-- The standard semi-simplex `Δₛ[n]` has no `m`-simplices for `m > n`. -/
lemma stdSimplex.isEmpty_obj {m n : ℕ} (h : n < m) : IsEmpty (Δₛ[n] _⦋m⦌ₛ) := by
  sorry

instance {m n : ℕ} : Finite (Δₛ[n] _⦋m⦌ₛ) := by
  sorry

end SemiSSet
