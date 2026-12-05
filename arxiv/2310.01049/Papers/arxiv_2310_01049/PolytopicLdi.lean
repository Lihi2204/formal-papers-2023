module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios S. Karachalios, Maryam Nezami,
   Georg Schildbach, Hossameldin S. Abbas, "Error Bounds in Nonlinear Model Predictive Control
   with Linear Differential Inclusions of Parametric-Varying Embeddings", arXiv:2310.01049,
   https://arxiv.org/abs/2310.01049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polytopic Linear Differential Inclusion Enclosures for Box-Constrained Maps

This module formalizes under standard Lean axioms the polytopic convex-hull enclosure results
for coordinatewise affine and bilinear matrix-vector maps over closed coordinate hyperrectangles,
supporting the linear differential inclusion (LDI) error-tube constructions of Karachalios,
Nezami, Schildbach, and Abbas (`arXiv:2310.01049`).

## Main declarations

- `boxSet`, `boxSet_def`, `mem_boxSet_iff`, `convex_boxSet`: closed coordinate hyperrectangles
  $\prod_{k} [a_k, b_k]$ in $\mathbb{R}^d$ and their convexity.
- `cornerVec`, `cornerVec_def`, `cornerVec_apply`, `cornerVec_mem_boxSet`: corner vectors of a
  coordinate box indexed by Boolean sign patterns.
- `boxCorners`, `boxCorners_def`, `mem_boxCorners_iff`, `card_boxCorners_le`,
  `boxSet_eq_convexHull_boxCorners`: finite vertex representation of a non-empty coordinate box
  with at most $2^d$ corners and its identification with the convex hull of its corners.
- `IsCoordAffine`, `isCoordAffine_def`, `isCoordAffine_iff`,
  `IsCoordAffine.image_boxSet_subset_convexHull`, `card_image_boxCorners_le`: coordinatewise
  affine maps into real vector spaces and polytopic convex-hull enclosures of box images.
- `linearBoxVertices`, `linearBoxVertices_def`, `card_linearBoxVertices_le`,
  `mulVec_mem_linearBoxVertices_hull`: polytopic vertex enclosures with at most $2^n$ vertices for
  fixed-matrix multiplication $v \mapsto M v$ over $v \in [v_{\mathrm{lo}}, v_{\mathrm{hi}}]$.
- `bilinearBoxVertices`, `bilinearBoxVertices_def`, `card_bilinearBoxVertices_le`,
  `mulVec_mem_bilinearBoxVertices_hull`: polytopic vertex enclosures with at most $2^{mn + n}$
  vertices for bilinear multiplication $(M, v) \mapsto M v$ over interval matrices
  $M \in [J_{\mathrm{lo}}, J_{\mathrm{hi}}]$ and interval vectors
  $v \in [v_{\mathrm{lo}}, v_{\mathrm{hi}}]$.
-/

@[expose] public section

namespace Papers.arxiv_2310_01049

open scoped Matrix

/-- The closed coordinate hyperrectangle (box) $\prod_{k} [a_k, b_k]$ in $\mathbb{R}^d$. -/
def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Icc (a k) (b k)

/-- Unfolding characterization of `boxSet` as a `Set.univ.pi` of closed intervals. -/
theorem boxSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = Set.univ.pi fun k ↦ Set.Icc (a k) (b k) :=
  rfl

/-- Membership in `boxSet a b` holds iff every coordinate lies between `a k` and `b k`. -/
@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ boxSet a b ↔ ∀ k, a k ≤ x k ∧ x k ≤ b k := by
  simp [boxSet_def]

/-- Every coordinate box `boxSet a b` is convex over `ℝ`. -/
theorem convex_boxSet {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (boxSet a b) :=
  convex_pi fun k _ ↦ convex_Icc (a k) (b k)

/-- The corner vector of the box `[a, b]` indexed by a Boolean sign pattern `s : Fin d → Bool`,
selecting `b k` when `s k = true` and `a k` when `s k = false`. -/
def cornerVec {d : ℕ} (a b : Fin d → ℝ) (s : Fin d → Bool) : Fin d → ℝ :=
  fun k ↦ if s k then b k else a k

/-- Definition of `cornerVec` by coordinatewise conditional selection between `b` and `a`. -/
theorem cornerVec_def {d : ℕ} (a b : Fin d → ℝ) (s : Fin d → Bool) :
    cornerVec a b s = fun k ↦ if s k then b k else a k :=
  rfl

/-- Evaluation of `cornerVec a b s` at coordinate `k`. -/
@[simp, grind =]
theorem cornerVec_apply {d : ℕ} (a b : Fin d → ℝ) (s : Fin d → Bool) (k : Fin d) :
    cornerVec a b s k = if s k then b k else a k :=
  rfl

/-- When `a k ≤ b k` for every coordinate `k`, every corner `cornerVec a b s` belongs to
`boxSet a b`. -/
theorem cornerVec_mem_boxSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    (s : Fin d → Bool) : cornerVec a b s ∈ boxSet a b := by
  rw [mem_boxSet_iff]
  intro k
  cases hs : s k <;> simp [hs, hab k]

/-- The finite set of all $2^d$ corner vertices `cornerVec a b s` of the box `[a, b]`. -/
noncomputable def boxCorners {d : ℕ} (a b : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (cornerVec a b)

/-- Definition of `boxCorners a b` as the image of `Finset.univ` under `cornerVec a b`. -/
theorem boxCorners_def {d : ℕ} (a b : Fin d → ℝ) :
    boxCorners a b = Finset.univ.image (cornerVec a b) :=
  rfl

/-- A vector `x` belongs to `boxCorners a b` iff it equals `cornerVec a b s` for some
Boolean pattern `s : Fin d → Bool`. -/
@[simp, grind =]
theorem mem_boxCorners_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ boxCorners a b ↔ ∃ s : Fin d → Bool, cornerVec a b s = x := by
  simp [boxCorners_def]

/-- The finite corner set `boxCorners a b` has cardinality at most $2^d$. -/
theorem card_boxCorners_le {d : ℕ} (a b : Fin d → ℝ) :
    (boxCorners a b).card ≤ 2 ^ d := by
  calc (boxCorners a b).card
      ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
    _ = 2 ^ d := by simp

/-- A map `Φ : (Fin d → ℝ) → E` is coordinatewise affine if varying any single coordinate
`k` along an affine combination `(1 - u) * t₁ + u * t₂` produces the corresponding affine
combination `(1 - u) • Φ (Function.update x k t₁) + u • Φ (Function.update x k t₂)`. -/
def IsCoordAffine {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : (Fin d → ℝ) → E) : Prop :=
  ∀ (k : Fin d) (x : Fin d → ℝ) (t₁ t₂ u : ℝ),
    Φ (Function.update x k ((1 - u) * t₁ + u * t₂)) =
      (1 - u) • Φ (Function.update x k t₁) + u • Φ (Function.update x k t₂)

/-- Unfolding characterization of coordinatewise affinity `IsCoordAffine Φ`. -/
theorem isCoordAffine_def {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : (Fin d → ℝ) → E) :
    IsCoordAffine Φ ↔
      ∀ (k : Fin d) (x : Fin d → ℝ) (t₁ t₂ u : ℝ),
        Φ (Function.update x k ((1 - u) * t₁ + u * t₂)) =
          (1 - u) • Φ (Function.update x k t₁) + u • Φ (Function.update x k t₂) :=
  Iff.rfl

/-- Simp characterization of coordinatewise affinity `IsCoordAffine Φ`. -/
@[simp, grind =]
theorem isCoordAffine_iff {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : (Fin d → ℝ) → E) :
    IsCoordAffine Φ ↔
      ∀ (k : Fin d) (x : Fin d → ℝ) (t₁ t₂ u : ℝ),
        Φ (Function.update x k ((1 - u) * t₁ + u * t₂)) =
          (1 - u) • Φ (Function.update x k t₁) + u • Φ (Function.update x k t₂) :=
  Iff.rfl

private lemma isCoordAffine_cons {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Φ : (Fin (d + 1) → ℝ) → E} (hΦ : IsCoordAffine Φ) (t : ℝ) :
    IsCoordAffine (fun z : Fin d → ℝ ↦ Φ (Fin.cons t z)) := by
  intro k z t₁ t₂ u
  simp only [Fin.cons_update]
  exact hΦ k.succ (Fin.cons t z) t₁ t₂ u

private lemma cornerVec_cons {d : ℕ} (a b : Fin (d + 1) → ℝ) (c : Bool)
    (s : Fin d → Bool) :
    Fin.cons (if c then b 0 else a 0) (cornerVec (Fin.tail a) (Fin.tail b) s) =
      cornerVec a b (Fin.cons c s) := by
  ext j
  cases j using Fin.cases <;> simp [cornerVec, Fin.tail]

private lemma image_boxCorners_cons_subset {d : ℕ} {E : Type*} [DecidableEq E]
    (Φ : (Fin (d + 1) → ℝ) → E) (a b : Fin (d + 1) → ℝ) (c : Bool) :
    ((boxCorners (Fin.tail a) (Fin.tail b)).image
        (fun z ↦ Φ (Fin.cons (if c then b 0 else a 0) z)) : Set E) ⊆
      ((boxCorners a b).image Φ : Set E) := by
  intro w hw
  rw [Finset.mem_coe, Finset.mem_image] at hw ⊢
  obtain ⟨v, hv, rfl⟩ := hw
  rw [mem_boxCorners_iff] at hv
  obtain ⟨s, rfl⟩ := hv
  refine ⟨cornerVec a b (Fin.cons c s), ?_, ?_⟩
  · exact mem_boxCorners_iff.mpr ⟨Fin.cons c s, rfl⟩
  · exact congrArg Φ (cornerVec_cons a b c s).symm

private lemma exists_unit_combo_of_mem_Icc {a₀ b₀ x₀ : ℝ}
    (hax : a₀ ≤ x₀) (hxb : x₀ ≤ b₀) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ 1 - u ∧ (1 - u) * a₀ + u * b₀ = x₀ := by
  by_cases hab : a₀ = b₀
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · linarith
    · linarith
  · have hlt : a₀ < b₀ := lt_of_le_of_ne (hax.trans hxb) hab
    have hpos : 0 < b₀ - a₀ := sub_pos.mpr hlt
    refine ⟨(x₀ - a₀) / (b₀ - a₀), div_nonneg (sub_nonneg.mpr hax) hpos.le, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one hpos]
      linarith
    · field_simp
      ring

private lemma image_boxSet_subset_convexHull_aux :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
      {Φ : (Fin d → ℝ) → E}, IsCoordAffine Φ → ∀ {a b : Fin d → ℝ}, (∀ k, a k ≤ b k) →
      Φ '' boxSet a b ⊆ convexHull ℝ ((boxCorners a b).image Φ : Set E)
  | 0, E, _, _, _, Φ, _, a, b, _, y, hy => by
    obtain ⟨x, _, rfl⟩ := hy
    have hx_eq : x = cornerVec a b (fun _ ↦ false) := by
      ext k
      exact k.elim0
    rw [hx_eq]
    exact subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  | d + 1, E, _, _, _, Φ, hΦ, a, b, hab, y, hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_boxSet_iff] at hx
    let a' : Fin d → ℝ := Fin.tail a
    let b' : Fin d → ℝ := Fin.tail b
    let x' : Fin d → ℝ := Fin.tail x
    let Φ₀ : (Fin d → ℝ) → E := fun z ↦ Φ (Fin.cons (a 0) z)
    let Φ₁ : (Fin d → ℝ) → E := fun z ↦ Φ (Fin.cons (b 0) z)
    have hab' : ∀ i : Fin d, a' i ≤ b' i := fun i ↦ hab i.succ
    have hx' : x' ∈ boxSet a' b' := mem_boxSet_iff.mpr fun i ↦ hx i.succ
    have hmem₀ : Φ₀ x' ∈ convexHull ℝ ((boxCorners a' b').image Φ₀ : Set E) :=
      image_boxSet_subset_convexHull_aux d (isCoordAffine_cons hΦ (a 0)) hab'
        (Set.mem_image_of_mem Φ₀ hx')
    have hmem₁ : Φ₁ x' ∈ convexHull ℝ ((boxCorners a' b').image Φ₁ : Set E) :=
      image_boxSet_subset_convexHull_aux d (isCoordAffine_cons hΦ (b 0)) hab'
        (Set.mem_image_of_mem Φ₁ hx')
    have hsub₀ : ((boxCorners a' b').image Φ₀ : Set E) ⊆
        ((boxCorners a b).image Φ : Set E) := by
      simpa [Φ₀, a', b'] using image_boxCorners_cons_subset Φ a b false
    have hsub₁ : ((boxCorners a' b').image Φ₁ : Set E) ⊆
        ((boxCorners a b).image Φ : Set E) := by
      simpa [Φ₁, a', b'] using image_boxCorners_cons_subset Φ a b true
    obtain ⟨u, hu₀, hu₁, hcomb⟩ := exists_unit_combo_of_mem_Icc (hx 0).1 (hx 0).2
    have hΦx : Φ x = (1 - u) • Φ₀ x' + u • Φ₁ x' := by
      conv_lhs => rw [← Fin.cons_self_tail x, ← hcomb]
      have h0 := hΦ 0 (Fin.cons 0 x') (a 0) (b 0) u
      simpa [Φ₀, Φ₁, x'] using h0
    rw [hΦx]
    exact (convex_convexHull ℝ _)
      (convexHull_mono hsub₀ hmem₀)
      (convexHull_mono hsub₁ hmem₁)
      hu₁ hu₀ (sub_add_cancel 1 u)

/-- The image of a non-empty coordinate box `boxSet a b` under a coordinatewise affine map `Φ`
is contained in the convex hull of the images of the box corners `(boxCorners a b).image Φ`. -/
theorem IsCoordAffine.image_boxSet_subset_convexHull {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [DecidableEq E] {Φ : (Fin d → ℝ) → E}
    (hΦ : IsCoordAffine Φ) {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    Φ '' boxSet a b ⊆ convexHull ℝ ((boxCorners a b).image Φ : Set E) :=
  image_boxSet_subset_convexHull_aux d hΦ hab

/-- The image of `boxCorners a b` under any map `Φ` has cardinality at most $2^d$. -/
theorem card_image_boxCorners_le {d : ℕ} {E : Type*} [DecidableEq E]
    (Φ : (Fin d → ℝ) → E) (a b : Fin d → ℝ) :
    ((boxCorners a b).image Φ).card ≤ 2 ^ d :=
  (Finset.card_image_le).trans (card_boxCorners_le a b)

private lemma update_convex_combo {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (t₁ t₂ u : ℝ) :
    Function.update x k ((1 - u) * t₁ + u * t₂) =
      (1 - u) • Function.update x k t₁ + u • Function.update x k t₂ := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp [smul_eq_mul]
  · simp [hj]
    ring

/-- Every non-empty coordinate box `boxSet a b` equals the convex hull of its finite vertex set
`boxCorners a b`. -/
theorem boxSet_eq_convexHull_boxCorners {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    boxSet a b = convexHull ℝ (boxCorners a b : Set (Fin d → ℝ)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_boxSet a b))
  · have hid : IsCoordAffine (id : (Fin d → ℝ) → (Fin d → ℝ)) :=
      fun k x t₁ t₂ u ↦ update_convex_combo x k t₁ t₂ u
    simpa using hid.image_boxSet_subset_convexHull hab
  · intro y hy
    rw [Finset.mem_coe, mem_boxCorners_iff] at hy
    obtain ⟨s, rfl⟩ := hy
    exact cornerVec_mem_boxSet hab s

/-- The finite set of at most $2^n$ image vertices obtained by multiplying a fixed matrix `M`
against all corners of the vector box `[vlo, vhi]`. -/
noncomputable def linearBoxVertices {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) : Finset (Fin m → ℝ) :=
  (boxCorners vlo vhi).image (M *ᵥ ·)

/-- Definition of `linearBoxVertices M vlo vhi` as the image of `boxCorners vlo vhi` under
`M *ᵥ ·`. -/
theorem linearBoxVertices_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) :
    linearBoxVertices M vlo vhi = (boxCorners vlo vhi).image (M *ᵥ ·) :=
  rfl

/-- The vertex set `linearBoxVertices M vlo vhi` has cardinality at most $2^n$. -/
theorem card_linearBoxVertices_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) :
    (linearBoxVertices M vlo vhi).card ≤ 2 ^ n :=
  card_image_boxCorners_le (M *ᵥ ·) vlo vhi

/-- Every matrix-vector product `M *ᵥ v` with `v` in the box `[vlo, vhi]` belongs to the
convex hull of `linearBoxVertices M vlo vhi`. -/
theorem mulVec_mem_linearBoxVertices_hull {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {vlo vhi v : Fin n → ℝ} (hv : ∀ s, vlo s ≤ v s ∧ v s ≤ vhi s) :
    M *ᵥ v ∈ convexHull ℝ (linearBoxVertices M vlo vhi : Set (Fin m → ℝ)) := by
  have haff : IsCoordAffine (fun x : Fin n → ℝ ↦ M *ᵥ x) := by
    intro k x t₁ t₂ u
    dsimp only
    rw [update_convex_combo, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hv_le : ∀ s, vlo s ≤ vhi s := fun s ↦ (hv s).1.trans (hv s).2
  have hv_mem : v ∈ boxSet vlo vhi := mem_boxSet_iff.mpr hv
  exact haff.image_boxSet_subset_convexHull hv_le (Set.mem_image_of_mem _ hv_mem)

/-- The finite set of at most $2^{mn + n}$ image vertices obtained by evaluating `(M, v) ↦ M *ᵥ v`
at all corners of the combined matrix-vector box `[Jlo, Jhi] × [vlo, vhi]` encoded in
`Fin (m * n + n) → ℝ` via `finProdFinEquiv` and `finSumFinEquiv`. -/
noncomputable def bilinearBoxVertices {m n : ℕ} (Jlo Jhi : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) : Finset (Fin m → ℝ) :=
  (boxCorners
    (fun k ↦ Sum.elim
      (fun p ↦ Jlo (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      vlo (finSumFinEquiv.symm k))
    (fun k ↦ Sum.elim
      (fun p ↦ Jhi (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      vhi (finSumFinEquiv.symm k))).image
    fun z ↦
      (Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) *ᵥ
        fun s ↦ z (finSumFinEquiv (Sum.inr s))

/-- Definition of `bilinearBoxVertices Jlo Jhi vlo vhi` as the image of the combined
matrix-vector box corners under `(M, v) ↦ M *ᵥ v`. -/
theorem bilinearBoxVertices_def {m n : ℕ} (Jlo Jhi : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) :
    bilinearBoxVertices Jlo Jhi vlo vhi =
      (boxCorners
        (fun k ↦ Sum.elim
          (fun p ↦ Jlo (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
          vlo (finSumFinEquiv.symm k))
        (fun k ↦ Sum.elim
          (fun p ↦ Jhi (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
          vhi (finSumFinEquiv.symm k))).image
        fun z ↦
          (Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) *ᵥ
            fun s ↦ z (finSumFinEquiv (Sum.inr s)) :=
  rfl

/-- The vertex set `bilinearBoxVertices Jlo Jhi vlo vhi` has cardinality at most $2^{mn + n}$. -/
theorem card_bilinearBoxVertices_le {m n : ℕ} (Jlo Jhi : Matrix (Fin m) (Fin n) ℝ)
    (vlo vhi : Fin n → ℝ) :
    (bilinearBoxVertices Jlo Jhi vlo vhi).card ≤ 2 ^ (m * n + n) := by
  rw [bilinearBoxVertices_def]
  exact card_image_boxCorners_le _ _ _

private lemma isCoordAffine_bilinearMulVec (m n : ℕ) :
    IsCoordAffine (fun z : Fin (m * n + n) → ℝ ↦
      (Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) *ᵥ
        fun s ↦ z (finSumFinEquiv (Sum.inr s))) := by
  let matOf : (Fin (m * n + n) → ℝ) → Matrix (Fin m) (Fin n) ℝ :=
    fun z ↦ Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))
  let vecOf : (Fin (m * n + n) → ℝ) → (Fin n → ℝ) :=
    fun z s ↦ z (finSumFinEquiv (Sum.inr s))
  have hmat_add : ∀ y₁ y₂, matOf (y₁ + y₂) = matOf y₁ + matOf y₂ := fun _ _ ↦ rfl
  have hmat_smul : ∀ (c : ℝ) y, matOf (c • y) = c • matOf y := fun _ _ ↦ rfl
  have hvec_add : ∀ y₁ y₂, vecOf (y₁ + y₂) = vecOf y₁ + vecOf y₂ := fun _ _ ↦ rfl
  have hvec_smul : ∀ (c : ℝ) y, vecOf (c • y) = c • vecOf y := fun _ _ ↦ rfl
  intro k z t₁ t₂ u
  change matOf (Function.update z k ((1 - u) * t₁ + u * t₂)) *ᵥ
      vecOf (Function.update z k ((1 - u) * t₁ + u * t₂)) =
    (1 - u) • (matOf (Function.update z k t₁) *ᵥ vecOf (Function.update z k t₁)) +
      u • (matOf (Function.update z k t₂) *ᵥ vecOf (Function.update z k t₂))
  rcases hsk : finSumFinEquiv.symm k with p | q
  · have hk : k = finSumFinEquiv (Sum.inl p) := (finSumFinEquiv.symm_apply_eq).mp hsk
    have hvec_const : ∀ t, vecOf (Function.update z k t) = vecOf z := by
      intro t
      ext s
      have hne : finSumFinEquiv (Sum.inr s) ≠ k := by
        rw [hk]
        exact finSumFinEquiv.injective.ne (by simp)
      exact Function.update_of_ne hne t z
    rw [hvec_const, hvec_const, hvec_const, update_convex_combo, hmat_add, hmat_smul, hmat_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  · have hk : k = finSumFinEquiv (Sum.inr q) := (finSumFinEquiv.symm_apply_eq).mp hsk
    have hmat_const : ∀ t, matOf (Function.update z k t) = matOf z := by
      intro t
      ext r s
      have hne : finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))) ≠ k := by
        rw [hk]
        exact finSumFinEquiv.injective.ne (by simp)
      exact Function.update_of_ne hne t z
    rw [hmat_const, hmat_const, hmat_const, update_convex_combo, hvec_add, hvec_smul, hvec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Every matrix-vector product `M *ᵥ v` with entrywise bounds `Jlo r s ≤ M r s ≤ Jhi r s` and
`vlo s ≤ v s ≤ vhi s` belongs to the convex hull of `bilinearBoxVertices Jlo Jhi vlo vhi`. -/
theorem mulVec_mem_bilinearBoxVertices_hull {m n : ℕ}
    {Jlo Jhi M : Matrix (Fin m) (Fin n) ℝ} {vlo vhi v : Fin n → ℝ}
    (hM : ∀ r s, Jlo r s ≤ M r s ∧ M r s ≤ Jhi r s)
    (hv : ∀ s, vlo s ≤ v s ∧ v s ≤ vhi s) :
    M *ᵥ v ∈ convexHull ℝ (bilinearBoxVertices Jlo Jhi vlo vhi : Set (Fin m → ℝ)) := by
  let a : Fin (m * n + n) → ℝ := fun k ↦ Sum.elim
    (fun p ↦ Jlo (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    vlo (finSumFinEquiv.symm k)
  let b : Fin (m * n + n) → ℝ := fun k ↦ Sum.elim
    (fun p ↦ Jhi (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    vhi (finSumFinEquiv.symm k)
  let z : Fin (m * n + n) → ℝ := fun k ↦ Sum.elim
    (fun p ↦ M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    v (finSumFinEquiv.symm k)
  let Φ : (Fin (m * n + n) → ℝ) → (Fin m → ℝ) := fun w ↦
    (Matrix.of fun r s ↦ w (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) *ᵥ
      fun s ↦ w (finSumFinEquiv (Sum.inr s))
  have hz_mem : z ∈ boxSet a b := by
    rw [mem_boxSet_iff]
    intro k
    rcases hsk : finSumFinEquiv.symm k with p | s
    · simp [a, b, z, hsk, hM]
    · simp [a, b, z, hsk, hv]
  have hab_le : ∀ k, a k ≤ b k :=
    fun k ↦ (mem_boxSet_iff.mp hz_mem k).1.trans (mem_boxSet_iff.mp hz_mem k).2
  have hΦz : Φ z = M *ᵥ v := by
    have hM_eq :
        (Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) = M := by
      ext r s
      simp only [Matrix.of_apply, z, finSumFinEquiv.symm_apply_apply, Sum.elim_inl,
        finProdFinEquiv.symm_apply_apply]
    have hv_eq : (fun s ↦ z (finSumFinEquiv (Sum.inr s))) = v := by
      ext s
      simp only [z, finSumFinEquiv.symm_apply_apply, Sum.elim_inr]
    change (Matrix.of fun r s ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, s))))) *ᵥ
        (fun s ↦ z (finSumFinEquiv (Sum.inr s))) = M *ᵥ v
    rw [hM_eq, hv_eq]
  rw [← hΦz]
  exact (isCoordAffine_bilinearMulVec m n).image_boxSet_subset_convexHull hab_le
    (Set.mem_image_of_mem Φ hz_mem)

end Papers.arxiv_2310_01049
