module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13070.EllOneSegments
public import Papers.arxiv_2305_13070.NSegmentSubspaces

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subspace Classification and Finite-Dimensional Embedding in `ℓ¹`

Formalization of Proposition 3 and the natural embedding `ℝ^n → ℓ¹` (`main.tex`, lines 431–466) of
Oleg Mushkarov and Nikolai Nikolov, *Areas associated to a quadrilateral* (`arXiv:2305.13070v1`):

* Countable families of hyperplane functionals `hyperplane9FormEllOne`, `hyperplane5FormEllOne`,
  and `hyperplane6FormEllOne` on `EllOne`, their linear independence, and the subspaces
  `subspace9EllOne`, `subspace5EllOne`, and `subspace6EllOne`.
* **Proposition 3(a) (`prop_three_a`)**, the universal refutation `prop_three_a_single_ray_ne` of
  its literal single-ray statement, and **Proposition 3(b) (`prop_three_b`)** (`main.tex`,
  lines 431–464).
* Natural linear embedding `embedFinToEllOne : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EllOne` and the
  equivalence `areaAttainableFin_iff_embedFinToEllOne` (`main.tex`, lines 464–466).
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators Filter Topology

/-! ### Hyperplanes, subspaces, and Proposition 3 -/

/-- Linear functional defining the `i`-th hyperplane `(9)` on `EllOne`. -/
noncomputable def hyperplane9FormEllOne (p p' : ℕ → ℝ) (k i : ℕ) : EllOne →ₗ[ℝ] ℝ where
  toFun x := x i + cramerCPrev p p' k i * x (k - 1) +
    cramerCCurr p p' k i * x k + cramerCNext p p' k i * x (k + 1)
  map_add' x y := by simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c x := by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Linear functional defining the `i`-th hyperplane `(5)` on `EllOne`. -/
noncomputable def hyperplane5FormEllOne (p p' : ℕ → ℝ) (i : ℕ) : EllOne →ₗ[ℝ] ℝ where
  toFun x :=
    (p i * p' (i + 1) - p (i + 1) * p' i) * x (i - 1) +
    (p (i + 1) * p' (i - 1) - p (i - 1) * p' (i + 1)) * x i +
    (p (i - 1) * p' i - p i * p' (i - 1)) * x (i + 1)
  map_add' x y := by simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c x := by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Linear functional defining the `i`-th hyperplane `(6)` on `EllOne`. -/
noncomputable def hyperplane6FormEllOne (p : ℕ → ℝ) (i : ℕ) : EllOne →ₗ[ℝ] ℝ where
  toFun x :=
    ((p (i + 1) + p i) / p (i - 1)) * x (i - 1) -
    ((p (i - 1) + 2 * p i + p (i + 1)) / p i) * x i +
    ((p (i - 1) + p i) / p (i + 1)) * x (i + 1)
  map_add' x y := by simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c x := by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The `3`-dimensional subspace of `EllOne` cut out by the countable family of hyperplanes `(9)`
for a fixed `k ≥ 1`. -/
noncomputable def subspace9EllOne (p p' : ℕ → ℝ) (k : ℕ) : Submodule ℝ EllOne :=
  ⨅ i : {i : ℕ // i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1},
    LinearMap.ker (hyperplane9FormEllOne p p' k i.1)

@[simp]
theorem mem_subspace9EllOne_iff (p p' : ℕ → ℝ) (k : ℕ) (x : EllOne) :
    x ∈ subspace9EllOne p p' k ↔
      ∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 →
        hyperplane9At p p' (fun j ↦ x j) k i := by
  simp only [subspace9EllOne, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane9FormEllOne,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane9At_def, Subtype.forall, and_imp]

/-- The `2`-dimensional subspace of `EllOne` cut out by the countable family of hyperplanes
`(5)`. -/
noncomputable def subspace5EllOne (p p' : ℕ → ℝ) : Submodule ℝ EllOne :=
  ⨅ i : {i : ℕ // 1 ≤ i}, LinearMap.ker (hyperplane5FormEllOne p p' i.1)

@[simp]
theorem mem_subspace5EllOne_iff (p p' : ℕ → ℝ) (x : EllOne) :
    x ∈ subspace5EllOne p p' ↔
      ∀ i : ℕ, 1 ≤ i → hyperplane5At p p' (fun j ↦ x j) i := by
  simp only [subspace5EllOne, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane5FormEllOne,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane5At_def, Subtype.forall]

/-- The `2`-dimensional subspace of `EllOne` cut out by the countable family of hyperplanes
`(6)`. -/
noncomputable def subspace6EllOne (p : ℕ → ℝ) : Submodule ℝ EllOne :=
  ⨅ i : {i : ℕ // 1 ≤ i}, LinearMap.ker (hyperplane6FormEllOne p i.1)

@[simp]
theorem mem_subspace6EllOne_iff (p : ℕ → ℝ) (x : EllOne) :
    x ∈ subspace6EllOne p ↔
      ∀ i : ℕ, 1 ≤ i → hyperplane6At p (fun j ↦ x j) i := by
  simp only [subspace6EllOne, Submodule.mem_iInf, LinearMap.mem_ker, hyperplane6FormEllOne,
    LinearMap.coe_mk, AddHom.coe_mk, hyperplane6At_def, Subtype.forall]

/-- The countable family of hyperplane functionals `(9)` in `EllOne` is linearly independent. -/
theorem linearIndependent_hyperplane9FormEllOne (p p' : ℕ → ℝ) (k : ℕ) :
    LinearIndependent ℝ
      (fun i : {i : ℕ // i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1} ↦
        hyperplane9FormEllOne p p' k i.1) := by
  rw [linearIndependent_iff]
  intro l hl
  ext j
  have heval := congrArg (fun f : EllOne →ₗ[ℝ] ℝ ↦ f (lp.single 1 j.1 (1 : ℝ))) hl
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul] at heval
  have hterm : ∀ s : {i : ℕ // i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1},
      l s * hyperplane9FormEllOne p p' k s.1 (lp.single 1 j.1 (1 : ℝ)) =
        if s = j then l j else 0 := by
    intro s
    simp only [hyperplane9FormEllOne, LinearMap.coe_mk, AddHom.coe_mk, lp.single_apply,
      Pi.single_apply, j.2.1.symm, j.2.2.1.symm, j.2.2.2.symm, ↓reduceIte, mul_zero, add_zero]
    by_cases hsj : s = j
    · subst hsj; simp
    · have hne : s.1 ≠ j.1 := fun h ↦ hsj (Subtype.ext h)
      simp only [hne, hsj, ↓reduceIte, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff] at heval
  split_ifs at heval with hj
  · exact heval
  · push Not at hj; exact hj

/-- Linear independence of a countable family of tridiagonal functionals in `EllOne` when all
upper-diagonal coefficients are nonzero. -/
theorem linearIndependent_tridiagFormEllOne
    (F : ℕ → EllOne →ₗ[ℝ] ℝ) (A B C : ℕ → ℝ)
    (hF : ∀ (m : ℕ) (x : EllOne), 1 ≤ m →
      F m x = A m * x (m - 1) + B m * x m + C m * x (m + 1))
    (hC : ∀ m, 1 ≤ m → C m ≠ 0) :
    LinearIndependent ℝ (fun i : {i : ℕ // 1 ≤ i} ↦ F i.1) := by
  rw [linearIndependent_iff]
  intro l hl
  ext s
  let M : ℕ := l.support.sup (fun t ↦ t.1) + 1
  have hleM : ∀ t : {i : ℕ // 1 ≤ i}, M ≤ t.1 → l t = 0 := by
    intro t ht; by_contra hne
    have hle : t.1 ≤ l.support.sup (fun r ↦ r.1) :=
      Finset.le_sup (f := fun r ↦ r.1) (Finsupp.mem_support_iff.mpr hne)
    dsimp [M] at ht; omega
  suffices hdown : ∀ d (t : {i : ℕ // 1 ≤ i}), M - t.1 < d → l t = 0 from
    hdown (M - s.1 + 1) s (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro t ht; omega
  | succ d ih =>
    intro t ht
    by_cases hlt : M - t.1 < d
    · exact ih t hlt
    · by_cases hgeM : M ≤ t.1
      · exact hleM t hgeM
      · have htm : M - t.1 = d := by omega
        let e : EllOne := lp.single 1 (t.1 + 1) (1 : ℝ)
        have heval := congrArg (fun f : EllOne →ₗ[ℝ] ℝ ↦ f e) hl
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
          LinearMap.zero_apply, LinearMap.smul_apply, smul_eq_mul] at heval
        have hterm : ∀ r : {i : ℕ // 1 ≤ i},
            l r * F r.1 e = if r = t then l t * C t.1 else 0 := by
          intro r
          by_cases hgt : t.1 < r.1
          · have hne : r ≠ t := fun h ↦ by subst h; omega
            have hr0 : l r = 0 := by
              by_cases hrM : M ≤ r.1
              · exact hleM r hrM
              · exact ih r (by omega)
            simp only [hr0, zero_mul, hne, ↓reduceIte]
          · rw [hF r.1 e r.2]
            have hm1 : r.1 - 1 ≠ t.1 + 1 := by omega
            have hm0 : r.1 ≠ t.1 + 1 := by omega
            simp only [e, lp.single_apply, Pi.single_apply, hm1, hm0, ↓reduceIte,
              mul_zero, zero_add]
            by_cases hrt : r = t
            · subst hrt; simp
            · have hne : r.1 + 1 ≠ t.1 + 1 := fun h ↦ hrt (Subtype.ext (by omega))
              simp only [hne, hrt, ↓reduceIte, mul_zero]
        simp only [hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff] at heval
        split_ifs at heval with htsupp
        · exact (mul_eq_zero.mp heval).resolve_right (hC t.1 t.2)
        · push Not at htsupp; exact htsupp

/-- Proportionality relation `p_i p'_j = p_j p'_i` for infinite sequences `p, p' : ℕ → ℝ`. -/
def IsProportionalSeq (p p' : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, p i * p' j = p j * p' i

theorem isProportionalSeq_def (p p' : ℕ → ℝ) :
    IsProportionalSeq p p' ↔ ∀ i j : ℕ, p i * p' j = p j * p' i := Iff.rfl

/-- Dichotomy for positive sequences `p, p' : ℕ → ℝ` with `Δ_i = 0` for all `i ≥ 1`: either `p`
and `p'` are proportional, or `i ↦ p_i / p'_i` is strictly monotone. -/
theorem deltaAt_eq_zero_inf_dichotomy {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0) :
    IsProportionalSeq p p' ∨
      (StrictMono (fun i : ℕ ↦ p i / p' i) ∨ StrictAnti (fun i : ℕ ↦ p i / p' i)) := by
  rcases lt_trichotomy (ratioStep p' 1) (ratioStep p 1) with hlt | heq | hgt
  · right; left; intro i j hij
    exact (deltaAt_eq_zero_ratio_dichotomy (m := j)
      (fun r _ ↦ hp r) (fun r _ ↦ hp' r) (fun r hr1 _ ↦ hdelta r hr1)).2.1 hlt i j hij le_rfl
  · left; intro i j; set m := max i j
    have hi := (deltaAt_eq_zero_ratio_dichotomy (m := m) (fun r _ ↦ hp r) (fun r _ ↦ hp' r)
      (fun r hr1 _ ↦ hdelta r hr1)).1 heq.symm i (le_max_left i j)
    have hj := (deltaAt_eq_zero_ratio_dichotomy (m := m) (fun r _ ↦ hp r) (fun r _ ↦ hp' r)
      (fun r hr1 _ ↦ hdelta r hr1)).1 heq.symm j (le_max_right i j)
    have hmul : (p i * p' j) * (p 0 * p' 0) = (p j * p' i) * (p 0 * p' 0) := by
      calc (p i * p' j) * (p 0 * p' 0) = (p i * p' 0) * (p 0 * p' j) := by ring
        _ = (p 0 * p' i) * (p j * p' 0) := by rw [hi, ← hj]
        _ = (p j * p' i) * (p 0 * p' 0) := by ring
    exact mul_right_cancel₀ (mul_ne_zero (ne_of_gt (hp 0)) (ne_of_gt (hp' 0))) hmul
  · right; right; intro i j hij
    exact (deltaAt_eq_zero_ratio_dichotomy (m := j)
      (fun r _ ↦ hp r) (fun r _ ↦ hp' r) (fun r hr1 _ ↦ hdelta r hr1)).2.2 hgt i j hij le_rfl

/-- The countable family of hyperplane functionals `(5)` in `EllOne` is linearly independent
when `Δ_i = 0` for all `i ≥ 1` and `p, p'` are not proportional. -/
theorem linearIndependent_hyperplane5FormEllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0)
    (hnprop : ¬ IsProportionalSeq p p') :
    LinearIndependent ℝ (fun i : {i : ℕ // 1 ≤ i} ↦ hyperplane5FormEllOne p p' i.1) := by
  have hdich := deltaAt_eq_zero_inf_dichotomy hp hp' hdelta
  have hmono : ∀ i j : ℕ, i ≠ j → p i * p' j ≠ p j * p' i := by
    rcases hdich with hprop | hsm | hsa
    · exact absurd hprop hnprop
    · intro i j hij hcross
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hlt' := hsm hlt; rw [div_lt_div_iff₀ (hp' i) (hp' j)] at hlt'; linarith
      · exact hij rfl
      · have hlt' := hsm hgt; rw [div_lt_div_iff₀ (hp' j) (hp' i)] at hlt'; linarith
    · intro i j hij hcross
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hlt' := hsa hlt; rw [div_lt_div_iff₀ (hp' j) (hp' i)] at hlt'; linarith
      · exact hij rfl
      · have hlt' := hsa hgt; rw [div_lt_div_iff₀ (hp' i) (hp' j)] at hlt'; linarith
  refine linearIndependent_tridiagFormEllOne (hyperplane5FormEllOne p p')
    (fun m ↦ p m * p' (m + 1) - p (m + 1) * p' m)
    (fun m ↦ p (m + 1) * p' (m - 1) - p (m - 1) * p' (m + 1))
    (fun m ↦ p (m - 1) * p' m - p m * p' (m - 1))
    (fun m x _ ↦ rfl) (fun m _ ↦ sub_ne_zero.mpr (hmono (m - 1) m (by omega)))

/-- The countable family of hyperplane functionals `(6)` in `EllOne` is linearly independent. -/
theorem linearIndependent_hyperplane6FormEllOne {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) :
    LinearIndependent ℝ (fun i : {i : ℕ // 1 ≤ i} ↦ hyperplane6FormEllOne p i.1) :=
  linearIndependent_tridiagFormEllOne (hyperplane6FormEllOne p)
    (fun m ↦ (p (m + 1) + p m) / p (m - 1))
    (fun m ↦ -((p (m - 1) + 2 * p m + p (m + 1)) / p m))
    (fun m ↦ (p (m - 1) + p m) / p (m + 1))
    (fun m x _ ↦ by dsimp [hyperplane6FormEllOne]; ring)
    (fun m _ ↦ ne_of_gt (div_pos (add_pos (hp _) (hp _)) (hp _)))

/-- Linear independence of `v₁, v₂, v₃` in `EllOne` when `Δ_k ≠ 0` (`1 ≤ k`). -/
theorem linearIndependent_vecV123EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0) :
    LinearIndependent ℝ
      ![vecV1EllOne hp hsum, vecV2EllOne hp' hsum', vecV3EllOne hp hp' hsum hsum'] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
  have hv0 : (![vecV1EllOne hp hsum, vecV2EllOne hp' hsum', vecV3EllOne hp hp' hsum hsum'] :
      Fin 3 → EllOne) 0 = vecV1EllOne hp hsum := rfl
  have hv1 : (![vecV1EllOne hp hsum, vecV2EllOne hp' hsum', vecV3EllOne hp hp' hsum hsum'] :
      Fin 3 → EllOne) 1 = vecV2EllOne hp' hsum' := rfl
  have hv2 : (![vecV1EllOne hp hsum, vecV2EllOne hp' hsum', vecV3EllOne hp hp' hsum hsum'] :
      Fin 3 → EllOne) 2 = vecV3EllOne hp hp' hsum hsum' := rfl
  rw [hv0, hv1, hv2] at hg
  have he (j : ℕ) : g 0 * p j + g 1 * p' j + g 2 * seqPrefixWeight p p' j = 0 := by
    simpa only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply] using
      congrArg (fun x : EllOne ↦ x j) hg
  have e0 := he (k - 1); have e1 := he k; have e2 := he (k + 1)
  set a₁ := p (k - 1); set a₂ := p k; set a₃ := p (k + 1)
  set b₁ := p' (k - 1); set b₂ := p' k; set b₃ := p' (k + 1)
  set c₁ := seqPrefixWeight p p' (k - 1); set c₂ := seqPrefixWeight p p' k
  set c₃ := seqPrefixWeight p p' (k + 1)
  have hD : det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ ≠ 0 := by
    dsimp [a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
    rw [det3_seqPrefixWeight_eq_neg_deltaAt p p' hk]; exact neg_ne_zero.mpr hdelta
  have hg0 : g 0 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination (b₂ * c₃ - b₃ * c₂) * e0 -
      (b₁ * c₃ - b₃ * c₁) * e1 + (b₁ * c₂ - b₂ * c₁) * e2
  have hg1 : g 1 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination -(a₂ * c₃ - a₃ * c₂) * e0 +
      (a₁ * c₃ - a₃ * c₁) * e1 - (a₁ * c₂ - a₂ * c₁) * e2
  have hg2 : g 2 * det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ = 0 := by
    rw [det3_def]; linear_combination (a₂ * b₃ - a₃ * b₂) * e0 -
      (a₁ * b₃ - a₃ * b₁) * e1 + (a₁ * b₂ - a₂ * b₁) * e2
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hD
  · exact (mul_eq_zero.mp hg1).resolve_right hD
  · exact (mul_eq_zero.mp hg2).resolve_right hD

/-- When `Δ_k ≠ 0` (`1 ≤ k`), the subspace `subspace9EllOne p p' k` equals
`Submodule.span ℝ {v₁, v₂, v₃}` and has dimension `3`. -/
theorem subspace9EllOne_eq_span {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0) :
    subspace9EllOne p p' k =
      Submodule.span ℝ {vecV1EllOne hp hsum, vecV2EllOne hp' hsum',
        vecV3EllOne hp hp' hsum hsum'} := by
  apply le_antisymm
  · intro x hx; rw [mem_subspace9EllOne_iff] at hx
    set a₁ := p (k - 1); set a₂ := p k; set a₃ := p (k + 1)
    set b₁ := p' (k - 1); set b₂ := p' k; set b₃ := p' (k + 1)
    set c₁ := seqPrefixWeight p p' (k - 1); set c₂ := seqPrefixWeight p p' k
    set c₃ := seqPrefixWeight p p' (k + 1); set D := det3 a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃
    have hD : D ≠ 0 := by
      dsimp [D, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
      rw [det3_seqPrefixWeight_eq_neg_deltaAt p p' hk]; exact neg_ne_zero.mpr hdelta
    set u₁ := x (k - 1); set u₂ := x k; set u₃ := x (k + 1)
    set α := det3 u₁ u₂ u₃ b₁ b₂ b₃ c₁ c₂ c₃ / D
    set β := det3 a₁ a₂ a₃ u₁ u₂ u₃ c₁ c₂ c₃ / D
    set γ := det3 a₁ a₂ a₃ b₁ b₂ b₃ u₁ u₂ u₃ / D
    set y : EllOne := α • vecV1EllOne hp hsum + β • vecV2EllOne hp' hsum' +
      γ • vecV3EllOne hp hp' hsum hsum'
    have hy_mem : y ∈ Submodule.span ℝ {vecV1EllOne hp hsum, vecV2EllOne hp' hsum',
        vecV3EllOne hp hp' hsum hsum'} :=
      add_mem (add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ γ (Submodule.subset_span (by simp)))
    have hy_eq : (fun j ↦ y j) = fun j ↦
        1 * (α * p j + β * p' j) + γ * seqPrefixWeight p p' j := by
      ext j; simp only [y, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply]; ring
    have hk_eq : y (k - 1) = u₁ ∧ y k = u₂ ∧ y (k + 1) = u₃ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [congrFun hy_eq (k - 1)]; dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
        field_simp [hD]; dsimp [D]; simp only [det3_def]; ring
      · rw [congrFun hy_eq k]; dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
        field_simp [hD]; dsimp [D]; simp only [det3_def]; ring
      · rw [congrFun hy_eq (k + 1)]; dsimp [α, β, γ, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃]
        field_simp [hD]; dsimp [D]; simp only [det3_def]; ring
    have hy_sub : ∀ i : ℕ, i ≠ k - 1 → i ≠ k → i ≠ k + 1 →
        hyperplane9At p p' (fun j ↦ y j) k i := by
      intro i _ _ _; rw [hy_eq]
      exact hyperplane9At_linear p p' _ _ k i 1 γ
        (hyperplane9At_linear p p' _ _ k i α β
          (hyperplane9At_left p p' hk hdelta i) (hyperplane9At_right p p' hk hdelta i))
        (hyperplane9At_seqPrefixWeight p p' hk hdelta i)
    have hxy : x = y := by
      ext i
      by_cases h1 : i = k - 1
      · rw [h1]; exact hk_eq.1.symm
      · by_cases h2 : i = k
        · rw [h2]; exact hk_eq.2.1.symm
        · by_cases h3 : i = k + 1
          · rw [h3]; exact hk_eq.2.2.symm
          · have hxi := hx i h1 h2 h3; have hyi := hy_sub i h1 h2 h3
            simp only [hyperplane9At_def, hk_eq.1, hk_eq.2.1, hk_eq.2.2] at hxi hyi; linarith
    rwa [hxy]
  · refine Submodule.span_le.mpr ?_
    rintro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [SetLike.mem_coe, mem_subspace9EllOne_iff]
      exact fun i _ _ _ ↦ hyperplane9At_left p p' hk hdelta i
    · rw [SetLike.mem_coe, mem_subspace9EllOne_iff]
      exact fun i _ _ _ ↦ hyperplane9At_right p p' hk hdelta i
    · rw [SetLike.mem_coe, mem_subspace9EllOne_iff]
      exact fun i _ _ _ ↦ hyperplane9At_seqPrefixWeight p p' hk hdelta i

theorem finrank_subspace9EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    {k : ℕ} (hk : 1 ≤ k) (hdelta : deltaAt p p' k ≠ 0) :
    Module.finrank ℝ (subspace9EllOne p p' k) = 3 := by
  rw [subspace9EllOne_eq_span hp hp' hsum hsum' hk hdelta]
  have hrange : ({vecV1EllOne hp hsum, vecV2EllOne hp' hsum',
      vecV3EllOne hp hp' hsum hsum'} : Set EllOne) =
      Set.range ![vecV1EllOne hp hsum, vecV2EllOne hp' hsum',
        vecV3EllOne hp hp' hsum hsum'] := by ext x; simp [or_comm, or_left_comm]
  rw [hrange, finrank_span_eq_card (linearIndependent_vecV123EllOne hp hp' hsum hsum' hk hdelta),
    Fintype.card_fin]

/-- **Proposition 3(a)** (`main.tex`, lines 435–440, 461–464): for positive `ℓ¹` sequences `p, p'`
with at least one `Δ_k ≠ 0` (`1 ≤ k`), `AreaAttainableEllOne p p'` is the union of two disjoint
open trihedral angles `OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄` in the
`3`-dimensional subspace `subspace9EllOne p p' k` cut out by countably many linearly independent
hyperplanes `(9)`, sharing the common open face `OpenAngle v₁ v₂` containing the ray
`OpenRay (v₁ + v₂)` disjoint from its edges. -/
theorem prop_three_a {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hex : ∃ k, 1 ≤ k ∧ deltaAt p p' k ≠ 0) :
    let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
    let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
    AreaAttainableEllOne p p' =
      OpenAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum') ∪
      OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV3EllOne hp₀ hp'₀ hsum hsum') ∪
      OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV4EllOne hp₀ hp'₀ hsum hsum') ∧
    Disjoint
      (OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV3EllOne hp₀ hp'₀ hsum hsum'))
      (OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV4EllOne hp₀ hp'₀ hsum hsum')) ∧
    OpenRay (vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum') ⊆
      OpenAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum') ∧
    Disjoint (OpenRay (vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum'))
      (OpenRay (vecV1EllOne hp₀ hsum)) ∧
    Disjoint (OpenRay (vecV1EllOne hp₀ hsum + vecV2EllOne hp'₀ hsum'))
      (OpenRay (vecV2EllOne hp'₀ hsum')) ∧
    ∃ k, 1 ≤ k ∧ deltaAt p p' k ≠ 0 ∧
      LinearIndependent ℝ
        (fun i : {i : ℕ // i ≠ k - 1 ∧ i ≠ k ∧ i ≠ k + 1} ↦
          hyperplane9FormEllOne p p' k i.1) ∧
      AreaAttainableEllOne p p' ⊆ (subspace9EllOne p p' k : Set EllOne) ∧
      subspace9EllOne p p' k =
        Submodule.span ℝ {vecV1EllOne hp₀ hsum, vecV2EllOne hp'₀ hsum',
          vecV3EllOne hp₀ hp'₀ hsum hsum'} ∧
      Module.finrank ℝ (subspace9EllOne p p' k) = 3 := by
  intro hp₀ hp'₀
  let v₁ := vecV1EllOne hp₀ hsum; let v₂ := vecV2EllOne hp'₀ hsum'
  let v₃ := vecV3EllOne hp₀ hp'₀ hsum hsum'; let v₄ := vecV4EllOne hp₀ hp'₀ hsum hsum'
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  rcases hex with ⟨k, hk1, hdelta⟩
  have hli_fun := Fintype.linearIndependent_iff.mp
    (linearIndependent_vecV123EllOne hp₀ hp'₀ hsum hsum' hk1 hdelta)
  have hunion : AreaAttainableEllOne p p' =
      OpenAngle v₁ v₂ ∪ OpenTrihedralAngle v₁ v₂ v₃ ∪ OpenTrihedralAngle v₁ v₂ v₄ :=
    areaAttainableEllOne_eq_union hp₀ hp'₀ hsum hsum' hP hP'
  have hv4 : v₄ = (∑' j, p' j) • v₁ + (∑' j, p j) • v₂ - v₃ :=
    eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')
  have hdisj : Disjoint (OpenTrihedralAngle v₁ v₂ v₃) (OpenTrihedralAngle v₁ v₂ v₄) := by
    rw [Set.disjoint_left]; rintro x ⟨a₁, b₁, c₁, _, _, hc₁, rfl⟩ ⟨a₂, b₂, c₂, _, _, hc₂, hx2⟩
    rw [hv4] at hx2
    have hcomb : (a₁ - a₂ - c₂ * ∑' j, p' j) • v₁ + (b₁ - b₂ - c₂ * ∑' j, p j) • v₂ +
        (c₁ + c₂) • v₃ = 0 := by
      calc _ = (a₁ • v₁ + b₁ • v₂ + c₁ • v₃) -
            (a₂ • v₁ + b₂ • v₂ + c₂ • ((∑' j, p' j) • v₁ + (∑' j, p j) • v₂ - v₃)) := by module
        _ = 0 := sub_eq_zero.mpr hx2
    have hc_sum : c₁ + c₂ = 0 :=
      hli_fun ![a₁ - a₂ - c₂ * ∑' j, p' j, b₁ - b₂ - c₂ * ∑' j, p j, c₁ + c₂]
        (by rw [Fin.sum_univ_three]; exact hcomb) 2
    linarith
  have hray1 : Disjoint (OpenRay (v₁ + v₂)) (OpenRay v₁) := by
    rw [Set.disjoint_left]; rintro x ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
    have hcomb : (t - s) • v₁ + t • v₂ + (0 : ℝ) • v₃ = 0 := by
      calc _ = t • (v₁ + v₂) - s • v₁ := by module
        _ = 0 := sub_eq_zero.mpr hs
    have ht0 : t = 0 := hli_fun ![t - s, t, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 1
    linarith
  have hray2 : Disjoint (OpenRay (v₁ + v₂)) (OpenRay v₂) := by
    rw [Set.disjoint_left]; rintro x ⟨t, ht, rfl⟩ ⟨s, _, hs⟩
    have hcomb : t • v₁ + (t - s) • v₂ + (0 : ℝ) • v₃ = 0 := by
      calc _ = t • (v₁ + v₂) - s • v₂ := by module
        _ = 0 := sub_eq_zero.mpr hs
    have ht0 : t = 0 := hli_fun ![t, t - s, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 0
    linarith
  have hsub9 : AreaAttainableEllOne p p' ⊆ (subspace9EllOne p p' k : Set EllOne) := by
    rw [hunion, subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk1 hdelta]
    have hv1 : v₁ ∈ Submodule.span ℝ ({v₁, v₂, v₃} : Set EllOne) :=
      Submodule.subset_span (by simp)
    have hv2 : v₂ ∈ Submodule.span ℝ ({v₁, v₂, v₃} : Set EllOne) :=
      Submodule.subset_span (by simp)
    have hv3 : v₃ ∈ Submodule.span ℝ ({v₁, v₂, v₃} : Set EllOne) :=
      Submodule.subset_span (by simp)
    have hv4_mem : v₄ ∈ Submodule.span ℝ ({v₁, v₂, v₃} : Set EllOne) := by
      rw [hv4]
      exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hv3
    rintro x ((⟨a, b, _, _, rfl⟩ | ⟨a, b, c, _, _, _, rfl⟩) | ⟨a, b, c, _, _, _, rfl⟩)
    · exact add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2)
    · exact add_mem (add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2))
        (Submodule.smul_mem _ c hv3)
    · exact add_mem (add_mem (Submodule.smul_mem _ a hv1) (Submodule.smul_mem _ b hv2))
        (Submodule.smul_mem _ c hv4_mem)
  exact ⟨hunion, hdisj, openRay_add_subset_openAngle _ _, hray1, hray2,
    ⟨k, hk1, hdelta, linearIndependent_hyperplane9FormEllOne p p' k, hsub9,
      subspace9EllOne_eq_span hp₀ hp'₀ hsum hsum' hk1 hdelta,
      finrank_subspace9EllOne hp₀ hp'₀ hsum hsum' hk1 hdelta⟩⟩

/-- Universal refutation of the literal single-ray description in Proposition 3(a) (`PON3`,
`main.tex`, lines 435–440): for positive `ℓ¹` sequences `p, p'` with at least one `Δ_k ≠ 0`
(`1 ≤ k`), `AreaAttainableEllOne p p'` is never equal to the union of any single open ray
`OpenRay w` with the two open trihedral angles `OpenTrihedralAngle v₁ v₂ v₃` and
`OpenTrihedralAngle v₁ v₂ v₄`, because trapezoids with `AB ∥ CD` realize the entire open face
`OpenAngle v₁ v₂`. -/
theorem prop_three_a_single_ray_ne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hex : ∃ k, 1 ≤ k ∧ deltaAt p p' k ≠ 0) (w : EllOne) :
    let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
    let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
    AreaAttainableEllOne p p' ≠
      OpenRay w ∪
      OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV3EllOne hp₀ hp'₀ hsum hsum') ∪
      OpenTrihedralAngle (vecV1EllOne hp₀ hsum) (vecV2EllOne hp'₀ hsum')
        (vecV4EllOne hp₀ hp'₀ hsum hsum') := by
  intro hp₀ hp'₀ heq
  let v₁ := vecV1EllOne hp₀ hsum
  let v₂ := vecV2EllOne hp'₀ hsum'
  let v₃ := vecV3EllOne hp₀ hp'₀ hsum hsum'
  let v₄ := vecV4EllOne hp₀ hp'₀ hsum hsum'
  rcases hex with ⟨k, hk1, hdelta⟩
  have hli_fun := Fintype.linearIndependent_iff.mp
    (linearIndependent_vecV123EllOne hp₀ hp'₀ hsum hsum' hk1 hdelta)
  have hv4 : v₄ = (∑' j, p' j) • v₁ + (∑' j, p j) • v₂ - v₃ :=
    eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')
  have hnot_tri : ∀ a b : ℝ,
      a • v₁ + b • v₂ ∉ OpenTrihedralAngle v₁ v₂ v₃ ∧
      a • v₁ + b • v₂ ∉ OpenTrihedralAngle v₁ v₂ v₄ := by
    intro a b
    constructor
    · rintro ⟨a', b', c', _, _, hc', hx⟩
      have hcomb : (a' - a) • v₁ + (b' - b) • v₂ + c' • v₃ = 0 := by
        calc _ = (a' • v₁ + b' • v₂ + c' • v₃) - (a • v₁ + b • v₂) := by module
          _ = 0 := sub_eq_zero.mpr hx.symm
      have hc0 : c' = 0 :=
        hli_fun ![a' - a, b' - b, c'] (by rw [Fin.sum_univ_three]; exact hcomb) 2
      linarith
    · rintro ⟨a', b', c', _, _, hc', hx⟩
      rw [hv4] at hx
      have hcomb : (a' + c' * ∑' j, p' j - a) • v₁ +
          (b' + c' * ∑' j, p j - b) • v₂ + (-c') • v₃ = 0 := by
        calc _ = (a' • v₁ + b' • v₂ +
              c' • ((∑' j, p' j) • v₁ + (∑' j, p j) • v₂ - v₃)) -
              (a • v₁ + b • v₂) := by module
          _ = 0 := sub_eq_zero.mpr hx.symm
      have hc0 : -c' = 0 :=
        hli_fun ![a' + c' * ∑' j, p' j - a, b' + c' * ∑' j, p j - b, -c']
          (by rw [Fin.sum_univ_three]; exact hcomb) 2
      linarith
  have hmem_ray : ∀ a b : ℝ, 0 < a → 0 < b → a • v₁ + b • v₂ ∈ OpenRay w := by
    intro a b ha hb
    have hmem : a • v₁ + b • v₂ ∈ AreaAttainableEllOne p p' := by
      rw [(prop_three_a hp hp' hsum hsum' ⟨k, hk1, hdelta⟩).1]
      exact Or.inl (Or.inl ⟨a, b, ha, hb, rfl⟩)
    rw [heq] at hmem
    rcases hmem with (hr | h3) | h4
    · exact hr
    · exact ((hnot_tri a b).1 h3).elim
    · exact ((hnot_tri a b).2 h4).elim
  rcases hmem_ray 1 1 zero_lt_one zero_lt_one with ⟨t₁, ht₁, hx₁⟩
  rcases hmem_ray 1 2 zero_lt_one two_pos with ⟨t₂, _, hx₂⟩
  have hcomb : (t₂ - t₁) • v₁ + (t₂ - 2 * t₁) • v₂ + (0 : ℝ) • v₃ = 0 := by
    calc _ = t₂ • ((1 : ℝ) • v₁ + (1 : ℝ) • v₂) -
          t₁ • ((1 : ℝ) • v₁ + (2 : ℝ) • v₂) := by module
      _ = t₂ • (t₁ • w) - t₁ • (t₂ • w) := by rw [← hx₁, ← hx₂]
      _ = 0 := by module
  have h1 : t₂ - t₁ = 0 :=
    hli_fun ![t₂ - t₁, t₂ - 2 * t₁, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 0
  have h2 : t₂ - 2 * t₁ = 0 :=
    hli_fun ![t₂ - t₁, t₂ - 2 * t₁, 0] (by rw [Fin.sum_univ_three]; exact hcomb) 1
  linarith

/-- Algebraic positivity helper for the `2 × 2` determinant `t_0 s_1 - s_0 t_1` of prefix and
suffix weights at indices `0` and `1`. -/
theorem two_step_weight_det_pos {p₀ p₁ p'₀ p'₁ R R' : ℝ}
    (hp0 : 0 < p₀) (hp1 : 0 < p₁) (hp'0 : 0 < p'₀) (hp'1 : 0 < p'₁)
    (hR : 0 ≤ R) (hR' : 0 ≤ R') :
    0 < (p₀ * p'₀ + p₀ * p'₁ + p'₀ * p₁ + p₀ * R' + p'₀ * R) *
          (p₁ * p'₁ + p₁ * p'₀ + p'₁ * p₀) -
        (p₀ * p'₀) * (p₁ * p'₁ + p₁ * R' + p'₁ * R) := by
  have hdecomp :
      (p₀ * p'₀ + p₀ * p'₁ + p'₀ * p₁ + p₀ * R' + p'₀ * R) * (p₁ * p'₁ + p₁ * p'₀ + p'₁ * p₀) -
      (p₀ * p'₀) * (p₁ * p'₁ + p₁ * R' + p'₁ * R) =
      (p₀ * p'₁ + p'₀ * p₁) * (p₁ * p'₀ + p'₁ * p₀) + p₀ * p'₀ * (p₁ * p'₀ + p'₁ * p₀) +
      (p₀ * p'₁ + p'₀ * p₁) * (p₁ * p'₁) + (p₀ * p₁ * p'₁ + p₀ ^ 2 * p'₁) * R' +
      (p'₀ * p₁ * p'₁ + p'₀ ^ 2 * p₁) * R := by ring
  rw [hdecomp]
  have h1 : 0 < (p₀ * p'₁ + p'₀ * p₁) * (p₁ * p'₀ + p'₁ * p₀) + p₀ * p'₀ * (p₁ * p'₀ + p'₁ * p₀) +
      (p₀ * p'₁ + p'₀ * p₁) * (p₁ * p'₁) := by positivity
  have h2 : 0 ≤ (p₀ * p₁ * p'₁ + p₀ ^ 2 * p'₁) * R' := mul_nonneg (by positivity) hR'
  have h3 : 0 ≤ (p'₀ * p₁ * p'₁ + p'₀ ^ 2 * p₁) * R := mul_nonneg (by positivity) hR
  linarith

/-- Positivity of `t_0 s_1 - s_0 t_1 > 0` for positive summable sequences `p, p'`. -/
theorem det_weights_zero_one_pos {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p') :
    0 < suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1 := by
  have hs0 : seqPrefixWeight p p' 0 = p 0 * p' 0 := by simp [seqPrefixWeight_def]; ring
  have hs1 : seqPrefixWeight p p' 1 = p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0 := by
    simp [seqPrefixWeight_def, Finset.sum_range_succ]; ring
  have h1p : (∑' j : ℕ, p (1 + j)) = p 1 + ∑' j : ℕ, p (2 + j) := by
    simpa only [Nat.reduceAdd] using tsum_nat_add_eq_add_succ hsum 1
  have h1p' : (∑' j : ℕ, p' (1 + j)) = p' 1 + ∑' j : ℕ, p' (2 + j) := by
    simpa only [Nat.reduceAdd] using tsum_nat_add_eq_add_succ hsum' 1
  have h0p : (∑' j : ℕ, p (0 + j)) = p 0 + p 1 + ∑' j : ℕ, p (2 + j) := by
    have h0 := tsum_nat_add_eq_add_succ hsum 0; simp only [zero_add] at h0 ⊢; linarith
  have h0p' : (∑' j : ℕ, p' (0 + j)) = p' 0 + p' 1 + ∑' j : ℕ, p' (2 + j) := by
    have h0 := tsum_nat_add_eq_add_succ hsum' 0; simp only [zero_add] at h0 ⊢; linarith
  have ht0 : suffixWeightInf p p' 0 =
      p 0 * p' 0 + p 0 * p' 1 + p' 0 * p 1 +
      p 0 * (∑' j : ℕ, p' (2 + j)) + p' 0 * (∑' j : ℕ, p (2 + j)) := by
    rw [suffixWeightInf_def, h0p, h0p']; ring
  have ht1 : suffixWeightInf p p' 1 =
      p 1 * p' 1 + p 1 * (∑' j : ℕ, p' (2 + j)) + p' 1 * (∑' j : ℕ, p (2 + j)) := by
    rw [suffixWeightInf_def, h1p, h1p']; ring
  rw [hs0, hs1, ht0, ht1]
  exact two_step_weight_det_pos (hp 0) (hp 1) (hp' 0) (hp' 1)
    (tsum_nonneg fun j ↦ le_of_lt (hp (2 + j))) (tsum_nonneg fun j ↦ le_of_lt (hp' (2 + j)))

/-- Linear independence of `v₃` and `v₄` in `EllOne` for positive summable sequences `p, p'`. -/
theorem linearIndependent_vecV34EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p') :
    LinearIndependent ℝ
      ![vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
        vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  have e0 := congrArg (fun x : EllOne ↦ x 0) hg
  have e1 := congrArg (fun x : EllOne ↦ x 1) hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lp.coeFn_add, lp.coeFn_smul,
    lp.coeFn_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    vecV3EllOne_apply, vecV4EllOne_apply] at e0 e1
  have hD := ne_of_gt (det_weights_zero_one_pos hp hp' hsum hsum')
  have hg0 : g 0 * (suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1) = 0 := by
    linear_combination suffixWeightInf p p' 0 * e1 - suffixWeightInf p p' 1 * e0
  have hg1 : g 1 * (suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1) = 0 := by
    linear_combination seqPrefixWeight p p' 1 * e0 - seqPrefixWeight p p' 0 * e1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hD
  · exact (mul_eq_zero.mp hg1).resolve_right hD

theorem finrank_span_vecV34EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p') :
    Module.finrank ℝ (Submodule.span ℝ
      ({vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
        vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'} :
        Set EllOne)) = 2 := by
  have hrange : ({vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
      vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'} :
      Set EllOne) =
      Set.range ![vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
        vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'] := by
    ext x; simp [or_comm]
  rw [hrange, finrank_span_eq_card (linearIndependent_vecV34EllOne hp hp' hsum hsum'),
    Fintype.card_fin]

/-- Positivity of the `2 × 2` determinant of prefix and suffix weights at indices `0` and `1` on
`Fin n` (`n ≥ 4`). -/
theorem fin_prefix_suffix_two_step_det_pos {n : ℕ} (hn : 4 ≤ n) {pn p'n : Fin n → ℝ}
    (hpn : ∀ i, 0 < pn i) (hp'n : ∀ i, 0 < p'n i) :
    0 < suffixWeight pn p'n ⟨0, by omega⟩ * prefixWeight pn p'n ⟨1, by omega⟩ -
      prefixWeight pn p'n ⟨0, by omega⟩ * suffixWeight pn p'n ⟨1, by omega⟩ := by
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hs0 : prefixWeight pn p'n ⟨0, by omega⟩ = pn ⟨0, by omega⟩ * p'n ⟨0, by omega⟩ := by
    have hle : Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp only [prefixWeight_def, hle, Finset.sum_singleton]; ring
  have hs1 : prefixWeight pn p'n ⟨1, by omega⟩ =
      pn ⟨1, by omega⟩ * p'n ⟨1, by omega⟩ + pn ⟨1, by omega⟩ * p'n ⟨0, by omega⟩ +
      p'n ⟨1, by omega⟩ * pn ⟨0, by omega⟩ := by
    have hle : Finset.univ.filter (fun r : Fin n ↦ r ≤ ⟨1, by omega⟩) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp only [prefixWeight_def, hle, Finset.sum_pair hne01]; ring
  let S2 := ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ)), pn r
  let S2' := ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ)), p'n r
  have hnot0 : (⟨0, by omega⟩ : Fin n) ∉
      insert ⟨1, by omega⟩ (Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ))) := by
    simp [Fin.ext_iff]
  have hnot1 : (⟨1, by omega⟩ : Fin n) ∉
      Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ)) := by simp
  have ht0 : suffixWeight pn p'n ⟨0, by omega⟩ =
      pn ⟨0, by omega⟩ * p'n ⟨0, by omega⟩ + pn ⟨0, by omega⟩ * p'n ⟨1, by omega⟩ +
      p'n ⟨0, by omega⟩ * pn ⟨1, by omega⟩ + pn ⟨0, by omega⟩ * S2' + p'n ⟨0, by omega⟩ * S2 := by
    have hge : Finset.univ.filter (fun r : Fin n ↦ (⟨0, by omega⟩ : Fin n) ≤ r) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
          (Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ)))) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp only [suffixWeight_def, hge, Finset.sum_insert hnot0, Finset.sum_insert hnot1,
      S2, S2']; ring
  have ht1 : suffixWeight pn p'n ⟨1, by omega⟩ =
      pn ⟨1, by omega⟩ * p'n ⟨1, by omega⟩ + pn ⟨1, by omega⟩ * S2' + p'n ⟨1, by omega⟩ * S2 := by
    have hge : Finset.univ.filter (fun r : Fin n ↦ (⟨1, by omega⟩ : Fin n) ≤ r) =
        insert ⟨1, by omega⟩ (Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ))) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp only [suffixWeight_def, hge, Finset.sum_insert hnot1, S2, S2']; ring
  rw [hs0, hs1, ht0, ht1]
  exact two_step_weight_det_pos (hpn _) (hpn _) (hp'n _) (hp'n _)
    (Finset.sum_nonneg fun r _ ↦ le_of_lt (hpn r)) (Finset.sum_nonneg fun r _ ↦ le_of_lt (hp'n r))

/-- Any submodule `S ≤ EllOne` containing `v₃` and `v₄` and contained in the hyperplane
intersection `(5)` (when non-proportional) or `(6)` (when proportional) equals `span {v₃, v₄}`. -/
theorem eq_span_vecV34EllOne_of_subspace56 {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0) (S : Submodule ℝ EllOne)
    (hv3 : vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum' ∈ S)
    (hv4 : vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum' ∈ S)
    (hsub : ∀ x ∈ S, (¬ IsProportionalSeq p p' → x ∈ subspace5EllOne p p') ∧
      (IsProportionalSeq p p' → x ∈ subspace6EllOne p)) :
    S = Submodule.span ℝ
      {vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
       vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'} := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  let v₃ := vecV3EllOne hp₀ hp'₀ hsum hsum'; let v₄ := vecV4EllOne hp₀ hp'₀ hsum hsum'
  apply le_antisymm
  · intro x hx
    set D := suffixWeightInf p p' 0 * seqPrefixWeight p p' 1 -
      seqPrefixWeight p p' 0 * suffixWeightInf p p' 1
    have hD : D ≠ 0 := ne_of_gt (det_weights_zero_one_pos hp hp' hsum hsum')
    set α := (x 1 * suffixWeightInf p p' 0 - x 0 * suffixWeightInf p p' 1) / D
    set β := (x 0 * seqPrefixWeight p p' 1 - x 1 * seqPrefixWeight p p' 0) / D
    set y : EllOne := α • v₃ + β • v₄
    have hy_mem : y ∈ Submodule.span ℝ ({v₃, v₄} : Set EllOne) :=
      add_mem (Submodule.smul_mem _ α (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ β (Submodule.subset_span (by simp)))
    set d : EllOne := x - y
    have hdS : d ∈ S :=
      sub_mem hx (add_mem (Submodule.smul_mem _ α hv3) (Submodule.smul_mem _ β hv4))
    have hd0 : d 0 = 0 := by
      simp only [d, y, v₃, v₄, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecV3EllOne_apply, vecV4EllOne_apply]
      dsimp [α, β]; field_simp [hD]; dsimp [D]; ring
    have hd1 : d 1 = 0 := by
      simp only [d, y, v₃, v₄, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecV3EllOne_apply, vecV4EllOne_apply]
      dsimp [α, β]; field_simp [hD]; dsimp [D]; ring
    have hxy : x - y = 0 := by
      ext j; simp only [lp.coeFn_zero, Pi.zero_apply]; change d j = 0
      set n := max 4 (j + 1); have hn : 4 ≤ n := le_max_left 4 (j + 1)
      have hjn : j < n := Nat.lt_of_succ_le (le_max_right 4 (j + 1))
      let pn : Fin n → ℝ := fun i ↦ p i.1; let p'n : Fin n → ℝ := fun i ↦ p' i.1
      let dn : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ d i.1)
      have hpn : ∀ i : Fin n, 0 < pn i := fun i ↦ hp i.1
      have hp'n : ∀ i : Fin n, 0 < p'n i := fun i ↦ hp' i.1
      have hdeltan : ∀ i, 1 ≤ i → i + 1 < n → deltaAtFin pn p'n i = 0 := by
        intro i hi1 hi2; simp only [deltaAtFin_def, hi1, hi2, and_self, ↓reduceDIte, pn, p'n]
        exact hdelta i hi1
      have hprop_iff : IsProportionalFin pn p'n ↔ IsProportionalSeq p p' := by
        refine ⟨fun hfin ↦ ?_, fun hseq i r ↦ hseq i.1 r.1⟩
        have h01 : p 0 * p' 1 = p 1 * p' 0 := hfin ⟨0, by omega⟩ ⟨1, by omega⟩
        rcases deltaAt_eq_zero_inf_dichotomy hp hp' hdelta with hseq | hsm | hsa
        · exact hseq
        · have hlt := hsm (show (0 : ℕ) < 1 by omega)
          rw [div_lt_div_iff₀ (hp' 0) (hp' 1)] at hlt; linarith
        · have hlt := hsa (show (0 : ℕ) < 1 by omega)
          rw [div_lt_div_iff₀ (hp' 1) (hp' 0)] at hlt; linarith
      have hspan_n : dn ∈ Submodule.span ℝ {vecV3Fin pn p'n, vecV4Fin pn p'n} := by
        by_cases hprop : IsProportionalFin pn p'n
        · rw [← subspace6Fin_eq_span hn hpn hp'n hdeltan hprop, mem_subspace6Fin_iff]
          intro i hi1 hi2
          have h6 := (mem_subspace6EllOne_iff p d).mp ((hsub d hdS).2 (hprop_iff.mp hprop)) i.1 hi1
          simp only [hyperplane6AtFin_def, hyperplane6At_def,
            extendFin_lt pn (by omega : (i : ℕ) - 1 < n), extendFin_lt pn (by omega : (i : ℕ) < n),
            extendFin_lt pn hi2, extendFin_lt dn (by omega : (i : ℕ) - 1 < n),
            extendFin_lt dn (by omega : (i : ℕ) < n), extendFin_lt dn hi2]
          exact h6
        · rw [← subspace5Fin_eq_span hn hpn hp'n hdeltan hprop, mem_subspace5Fin_iff]
          intro i hi1 hi2
          have h5 := (mem_subspace5EllOne_iff p p' d).mp ((hsub d hdS).1 (hprop_iff.not.mp hprop))
            i.1 hi1
          simp only [hyperplane5AtFin_def, hyperplane5At_def,
            extendFin_lt pn (by omega : (i : ℕ) - 1 < n), extendFin_lt pn (by omega : (i : ℕ) < n),
            extendFin_lt pn hi2, extendFin_lt p'n (by omega : (i : ℕ) - 1 < n),
            extendFin_lt p'n (by omega : (i : ℕ) < n), extendFin_lt p'n hi2,
            extendFin_lt dn (by omega : (i : ℕ) - 1 < n),
            extendFin_lt dn (by omega : (i : ℕ) < n), extendFin_lt dn hi2]
          exact h5
      rcases Submodule.mem_span_pair.mp hspan_n with ⟨a, b, hab⟩
      have he0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) hab
      have he1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨1, by omega⟩) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecV3Fin_apply, vecV4Fin_apply,
        dn, WithLp.equiv_symm_apply, hd0, hd1] at he0 he1
      have hDn_ne := ne_of_gt (fin_prefix_suffix_two_step_det_pos hn hpn hp'n)
      have ha0 : a * (suffixWeight pn p'n ⟨0, by omega⟩ * prefixWeight pn p'n ⟨1, by omega⟩ -
          prefixWeight pn p'n ⟨0, by omega⟩ * suffixWeight pn p'n ⟨1, by omega⟩) = 0 := by
        linear_combination suffixWeight pn p'n ⟨0, by omega⟩ * he1 -
          suffixWeight pn p'n ⟨1, by omega⟩ * he0
      have hb0 : b * (suffixWeight pn p'n ⟨0, by omega⟩ * prefixWeight pn p'n ⟨1, by omega⟩ -
          prefixWeight pn p'n ⟨0, by omega⟩ * suffixWeight pn p'n ⟨1, by omega⟩) = 0 := by
        linear_combination prefixWeight pn p'n ⟨1, by omega⟩ * he0 -
          prefixWeight pn p'n ⟨0, by omega⟩ * he1
      have ha_eq : a = 0 := (mul_eq_zero.mp ha0).resolve_right hDn_ne
      have hb_eq : b = 0 := (mul_eq_zero.mp hb0).resolve_right hDn_ne
      have hj_eq := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨j, hjn⟩) hab
      simp only [ha_eq, hb_eq, zero_smul, add_zero, PiLp.zero_apply, dn,
        WithLp.equiv_symm_apply] at hj_eq
      exact hj_eq.symm
    rwa [sub_eq_zero.mp hxy]
  · refine Submodule.span_le.mpr ?_
    rintro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption

theorem vecV1EllOne_mem_subspace6EllOne {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hsum : Summable p) :
    vecV1EllOne (fun i ↦ le_of_lt (hp i)) hsum ∈ subspace6EllOne p := by
  rw [mem_subspace6EllOne_iff]; intro i _
  exact hyperplane6At_self p (ne_of_gt (hp (i - 1))) (ne_of_gt (hp i)) (ne_of_gt (hp (i + 1)))

theorem subspace5EllOne_eq_span {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0) (hnprop : ¬ IsProportionalSeq p p') :
    subspace5EllOne p p' = Submodule.span ℝ
      {vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
       vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'} := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  have hv3_sub : vecV3EllOne hp₀ hp'₀ hsum hsum' ∈ subspace5EllOne p p' := by
    rw [mem_subspace5EllOne_iff]; intro i hi
    change hyperplane5At p p' (seqPrefixWeight p p') i
    rw [hyperplane5At_seqPrefixWeight_iff p p' hi]; exact hdelta i hi
  have hv4_sub : vecV4EllOne hp₀ hp'₀ hsum hsum' ∈ subspace5EllOne p p' := by
    rw [eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')]
    have hv1 : vecV1EllOne hp₀ hsum ∈ subspace5EllOne p p' := by
      rw [mem_subspace5EllOne_iff]; exact fun i _ ↦ hyperplane5At_left p p' i
    have hv2 : vecV2EllOne hp'₀ hsum' ∈ subspace5EllOne p p' := by
      rw [mem_subspace5EllOne_iff]; exact fun i _ ↦ hyperplane5At_right p p' i
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)) hv3_sub
  exact eq_span_vecV34EllOne_of_subspace56 hp hp' hsum hsum' hdelta (subspace5EllOne p p')
    hv3_sub hv4_sub (fun _ hx ↦ ⟨fun _ ↦ hx, fun hprop ↦ absurd hprop hnprop⟩)

theorem subspace6EllOne_eq_span {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0) (hprop : IsProportionalSeq p p') :
    subspace6EllOne p = Submodule.span ℝ
      {vecV3EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum',
       vecV4EllOne (fun i ↦ le_of_lt (hp i)) (fun i ↦ le_of_lt (hp' i)) hsum hsum'} := by
  let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
  let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
  set c := p' 0 / p 0
  have hprop_c : ∀ j : ℕ, p' j = c * p j := by
    intro j; have h := hprop 0 j; dsimp [c]; field_simp [ne_of_gt (hp 0)]; linarith
  have hv1_sub : vecV1EllOne hp₀ hsum ∈ subspace6EllOne p := vecV1EllOne_mem_subspace6EllOne hp hsum
  have hv3_sub : vecV3EllOne hp₀ hp'₀ hsum hsum' ∈ subspace6EllOne p := by
    rw [mem_subspace6EllOne_iff]; intro i hi
    exact hyperplane6At_seqPrefixWeight_of_proportional p p' hi
      (ne_of_gt (hp (i - 1))) (ne_of_gt (hp i)) (ne_of_gt (hp (i + 1))) c hprop_c
  have hv4_sub : vecV4EllOne hp₀ hp'₀ hsum hsum' ∈ subspace6EllOne p := by
    have hv2 : vecV2EllOne hp'₀ hsum' = c • vecV1EllOne hp₀ hsum := by ext j; exact hprop_c j
    rw [eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum'), hv2]
    exact sub_mem (add_mem (Submodule.smul_mem _ _ hv1_sub)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv1_sub))) hv3_sub
  exact eq_span_vecV34EllOne_of_subspace56 hp hp' hsum hsum' hdelta (subspace6EllOne p)
    hv3_sub hv4_sub (fun _ hx ↦ ⟨fun hnprop ↦ absurd hprop hnprop, fun _ ↦ hx⟩)

/-- **Proposition 3(b)** (`main.tex`, lines 442–443, 461–464): for positive `ℓ¹` sequences `p, p'`
with all `Δ_i = 0` (`1 ≤ i`), `AreaAttainableEllOne p p' = OpenAngle v₃ v₄`, a `2`-dimensional
open angle contained in the `2`-dimensional plane cut out by countably many linearly independent
hyperplanes `(5)` (when `p` and `p'` are not proportional) or `(6)` (when `p` and `p'` are
proportional). -/
theorem prop_three_b {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hsum : Summable p) (hsum' : Summable p')
    (hdelta : ∀ i, 1 ≤ i → deltaAt p p' i = 0) :
    let hp₀ : ∀ i, 0 ≤ p i := fun i ↦ le_of_lt (hp i)
    let hp'₀ : ∀ i, 0 ≤ p' i := fun i ↦ le_of_lt (hp' i)
    AreaAttainableEllOne p p' =
      OpenAngle (vecV3EllOne hp₀ hp'₀ hsum hsum') (vecV4EllOne hp₀ hp'₀ hsum hsum') ∧
    LinearIndependent ℝ
      ![vecV3EllOne hp₀ hp'₀ hsum hsum', vecV4EllOne hp₀ hp'₀ hsum hsum'] ∧
    (¬ IsProportionalSeq p p' →
      LinearIndependent ℝ (fun i : {i : ℕ // 1 ≤ i} ↦ hyperplane5FormEllOne p p' i.1) ∧
      AreaAttainableEllOne p p' ⊆ (subspace5EllOne p p' : Set EllOne) ∧
      subspace5EllOne p p' = Submodule.span ℝ
        {vecV3EllOne hp₀ hp'₀ hsum hsum', vecV4EllOne hp₀ hp'₀ hsum hsum'} ∧
      Module.finrank ℝ (subspace5EllOne p p') = 2) ∧
    (IsProportionalSeq p p' →
      LinearIndependent ℝ (fun i : {i : ℕ // 1 ≤ i} ↦ hyperplane6FormEllOne p i.1) ∧
      AreaAttainableEllOne p p' ⊆ (subspace6EllOne p : Set EllOne) ∧
      subspace6EllOne p = Submodule.span ℝ
        {vecV3EllOne hp₀ hp'₀ hsum hsum', vecV4EllOne hp₀ hp'₀ hsum hsum'} ∧
      Module.finrank ℝ (subspace6EllOne p) = 2) := by
  intro hp₀ hp'₀
  let v₁ := vecV1EllOne hp₀ hsum; let v₂ := vecV2EllOne hp'₀ hsum'
  let v₃ := vecV3EllOne hp₀ hp'₀ hsum hsum'; let v₄ := vecV4EllOne hp₀ hp'₀ hsum hsum'
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  have hspan_mem (a a' : ℕ → ℝ) (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
      (hsa : Summable a) (hsa' : Summable a') (hda : ∀ i, 1 ≤ i → deltaAt a a' i = 0) :
      let w₁ := vecV1EllOne (fun i ↦ le_of_lt (ha i)) hsa
      let w₂ := vecV2EllOne (fun i ↦ le_of_lt (ha' i)) hsa'
      let w₃ := vecV3EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa'
      let w₄ := vecV4EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa'
      w₁ ∈ Submodule.span ℝ ({w₃, w₄} : Set EllOne) ∧
      w₂ ∈ Submodule.span ℝ ({w₃, w₄} : Set EllOne) := by
    intro w₁ w₂ w₃ w₄
    by_cases hprop : IsProportionalSeq a a'
    · have hsp : subspace6EllOne a = Submodule.span ℝ ({w₃, w₄} : Set EllOne) :=
        subspace6EllOne_eq_span ha ha' hsa hsa' hda hprop
      have hv1 : w₁ ∈ Submodule.span ℝ ({w₃, w₄} : Set EllOne) :=
        hsp ▸ vecV1EllOne_mem_subspace6EllOne ha hsa
      have haP : ∑' j, a j ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (ha 0) (hsa.le_tsum 0 (fun j _ ↦ le_of_lt (ha j))))
      have heq : w₂ = (∑' j, a j)⁻¹ • (w₃ + w₄ - (∑' j, a' j) • w₁) := by
        rw [vecV3EllOne_add_vecV4EllOne, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ haP,
          one_smul]
      refine ⟨hv1, ?_⟩; rw [heq]
      exact Submodule.smul_mem _ _ (sub_mem (add_mem (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ hv1))
    · have hsp : subspace5EllOne a a' = Submodule.span ℝ ({w₃, w₄} : Set EllOne) :=
        subspace5EllOne_eq_span ha ha' hsa hsa' hda hprop
      refine ⟨hsp ▸ ?_, hsp ▸ ?_⟩
      · rw [mem_subspace5EllOne_iff]; exact fun i _ ↦ hyperplane5At_left a a' i
      · rw [mem_subspace5EllOne_iff]; exact fun i _ ↦ hyperplane5At_right a a' i
  have hnoninc_both : ∀ (a a' : ℕ → ℝ) (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
      (hsa : Summable a) (hsa' : Summable a') (hda : ∀ i, 1 ≤ i → deltaAt a a' i = 0),
      (∀ i j, i ≤ j → a j / a' j ≤ a i / a' i) →
      vecV1EllOne (fun i ↦ le_of_lt (ha i)) hsa ∈ OpenAngle
        (vecV3EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa')
        (vecV4EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa') ∧
      vecV2EllOne (fun i ↦ le_of_lt (ha' i)) hsa' ∈ OpenAngle
        (vecV3EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa')
        (vecV4EllOne (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (ha' i)) hsa hsa') := by
    intro a a' ha ha' hsa hsa' hda hnoninc
    obtain ⟨hv1_sp, hv2_sp⟩ := hspan_mem a a' ha ha' hsa hsa' hda
    rcases Submodule.mem_span_pair.mp hv1_sp with ⟨α₁, β₁, hαβ₁⟩
    rcases Submodule.mem_span_pair.mp hv2_sp with ⟨α₂, β₂, hαβ₂⟩
    have ht0_pos : 0 < suffixWeightInf a a' 0 := suffixWeightInf_pos ha ha' hsa hsa' 0
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑' j : ℕ, a' (N + j)) Filter.atTop (𝓝 0) := by
      simpa only [add_comm _ _] using tendsto_sum_nat_add a'
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 _
      (div_pos ht0_pos (mul_pos two_pos (ha 0)))) with ⟨N₀, hN₀⟩
    set N := max 1 N₀
    have hT_lt : (∑' j : ℕ, a' (N + j)) < suffixWeightInf a a' 0 / (2 * a 0) :=
      hN₀ N (le_max_right 1 N₀)
    have hTN_le : suffixWeightInf a a' N ≤ 2 * a N * ∑' j : ℕ, a' (N + j) := by
      have hsN : Summable (fun j : ℕ ↦ a (N + j)) := by
        simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr hsa
      have hs'N : Summable (fun j : ℕ ↦ a' (N + j)) := by
        simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr hsa'
      have hterm : ∀ j : ℕ, a (N + j) ≤ (a N / a' N) * a' (N + j) := by
        intro j; have hle := hnoninc N (N + j) (Nat.le_add_right N j)
        rw [div_le_div_iff₀ (ha' (N + j)) (ha' N)] at hle
        rw [div_mul_eq_mul_div, le_div_iff₀ (ha' N)]; linarith
      have hsum_le : (∑' j : ℕ, a (N + j)) ≤ (a N / a' N) * ∑' j : ℕ, a' (N + j) := by
        rw [← tsum_mul_left]; exact hsN.tsum_le_tsum hterm (hs'N.mul_left _)
      rw [suffixWeightInf_def]
      have hmul : a' N * (∑' j : ℕ, a (N + j)) ≤ a N * ∑' j : ℕ, a' (N + j) := by
        calc a' N * (∑' j : ℕ, a (N + j))
            ≤ a' N * ((a N / a' N) * ∑' j : ℕ, a' (N + j)) :=
              mul_le_mul_of_nonneg_left hsum_le (le_of_lt (ha' N))
          _ = a N * ∑' j : ℕ, a' (N + j) := by field_simp [ne_of_gt (ha' N)]
      have hpos_prod : 0 < a N * a' N := mul_pos (ha N) (ha' N); linarith
    have hs0_eq : seqPrefixWeight a a' 0 = a 0 * a' 0 := by simp [seqPrefixWeight_def]; ring
    have hmemN : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle_a' : a' 0 ≤ ∑ j ∈ Finset.range N, a' j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (ha' j)) hmemN
    have hle_a : a 0 ≤ ∑ j ∈ Finset.range N, a j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (ha j)) hmemN
    have hsN_split : seqPrefixWeight a a' N =
        a N * (∑ j ∈ Finset.range N, a' j) + a' N * (∑ j ∈ Finset.range N, a j) +
        a N * a' N := by simp only [seqPrefixWeight_def, Finset.sum_range_succ]; ring
    have hsN_gt1 : a N * a' 0 < seqPrefixWeight a a' N := by
      have hm1 := mul_le_mul_of_nonneg_left hle_a' (le_of_lt (ha N))
      have hm2 := mul_le_mul_of_nonneg_left hle_a (le_of_lt (ha' N))
      have hpos1 := mul_pos (ha' N) (ha 0); have hpos2 := mul_pos (ha N) (ha' N); linarith
    have hsN_gt2 : a' N * a 0 < seqPrefixWeight a a' N := by
      have hm1 := mul_le_mul_of_nonneg_left hle_a' (le_of_lt (ha N))
      have hm2 := mul_le_mul_of_nonneg_left hle_a (le_of_lt (ha' N))
      have hpos1 := mul_pos (ha N) (ha' 0); have hpos2 := mul_pos (ha N) (ha' N); linarith
    have h2T : 2 * a 0 * ∑' j : ℕ, a' (N + j) < suffixWeightInf a a' 0 := by
      rwa [lt_div_iff₀ (mul_pos two_pos (ha 0)), mul_comm _ (2 * a 0)] at hT_lt
    have hnum1_a : 0 < a N * suffixWeightInf a a' 0 - a 0 * suffixWeightInf a a' N := by
      have hmul1 : a 0 * suffixWeightInf a a' N ≤ a N * (2 * a 0 * ∑' j : ℕ, a' (N + j)) := by
        calc a 0 * suffixWeightInf a a' N
            ≤ a 0 * (2 * a N * ∑' j : ℕ, a' (N + j)) :=
              mul_le_mul_of_nonneg_left hTN_le (le_of_lt (ha 0))
          _ = a N * (2 * a 0 * ∑' j : ℕ, a' (N + j)) := by ring
      have hmul2 := mul_lt_mul_of_pos_left h2T (ha N); linarith
    have hnum1_b : 0 < seqPrefixWeight a a' N * a 0 - seqPrefixWeight a a' 0 * a N := by
      have hm := mul_lt_mul_of_pos_right hsN_gt1 (ha 0); rw [hs0_eq]; linarith
    have hnum2_a : 0 < a' N * suffixWeightInf a a' 0 - a' 0 * suffixWeightInf a a' N := by
      have hle0 : a N / a' N ≤ a 0 / a' 0 := hnoninc 0 N (Nat.zero_le N)
      rw [div_le_div_iff₀ (ha' N) (ha' 0)] at hle0
      have hT_nn : 0 ≤ ∑' j : ℕ, a' (N + j) := tsum_nonneg (fun j ↦ le_of_lt (ha' (N + j)))
      have hTN_a' : a' 0 * suffixWeightInf a a' N ≤ a' N * (2 * a 0 * ∑' j : ℕ, a' (N + j)) := by
        calc a' 0 * suffixWeightInf a a' N
            ≤ a' 0 * (2 * a N * ∑' j : ℕ, a' (N + j)) :=
              mul_le_mul_of_nonneg_left hTN_le (le_of_lt (ha' 0))
          _ = 2 * (a N * a' 0) * ∑' j : ℕ, a' (N + j) := by ring
          _ ≤ 2 * (a 0 * a' N) * ∑' j : ℕ, a' (N + j) :=
              mul_le_mul_of_nonneg_right (by linarith) hT_nn
          _ = a' N * (2 * a 0 * ∑' j : ℕ, a' (N + j)) := by ring
      have hmul2 := mul_lt_mul_of_pos_left h2T (ha' N); linarith
    have hnum2_b : 0 < seqPrefixWeight a a' N * a' 0 - seqPrefixWeight a a' 0 * a' N := by
      have hm := mul_lt_mul_of_pos_right hsN_gt2 (ha' 0); rw [hs0_eq]; linarith
    have hpos_of_eq (u₀ uN α β : ℝ) (hu₀ : 0 < u₀)
        (he0 : α * seqPrefixWeight a a' 0 + β * suffixWeightInf a a' 0 = u₀)
        (heN : α * seqPrefixWeight a a' N + β * suffixWeightInf a a' N = uN)
        (h1 : 0 < uN * suffixWeightInf a a' 0 - u₀ * suffixWeightInf a a' N)
        (h2 : 0 < seqPrefixWeight a a' N * u₀ - seqPrefixWeight a a' 0 * uN) :
        0 < α ∧ 0 < β := by
      set Δ := seqPrefixWeight a a' N * suffixWeightInf a a' 0 -
        seqPrefixWeight a a' 0 * suffixWeightInf a a' N
      have hΔα : Δ * α = uN * suffixWeightInf a a' 0 - u₀ * suffixWeightInf a a' N := by
        dsimp [Δ]; linear_combination suffixWeightInf a a' 0 * heN - suffixWeightInf a a' N * he0
      have hΔβ : Δ * β = seqPrefixWeight a a' N * u₀ - seqPrefixWeight a a' 0 * uN := by
        dsimp [Δ]; linear_combination seqPrefixWeight a a' N * he0 - seqPrefixWeight a a' 0 * heN
      have hΔ_pos : 0 < Δ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hlt
        · rw [h0, zero_mul] at hΔα; linarith
        · have hα_neg : α < 0 := by nlinarith
          have hβ_neg : β < 0 := by nlinarith
          have hs0_pos := seqPrefixWeight_pos ha ha' 0; nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    have e1_0 := congrArg (fun x : EllOne ↦ x 0) hαβ₁
    have e1_N := congrArg (fun x : EllOne ↦ x N) hαβ₁
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecV1EllOne_apply, vecV3EllOne_apply, vecV4EllOne_apply] at e1_0 e1_N
    obtain ⟨hα₁, hβ₁⟩ := hpos_of_eq (a 0) (a N) α₁ β₁ (ha 0) e1_0 e1_N hnum1_a hnum1_b
    have e2_0 := congrArg (fun x : EllOne ↦ x 0) hαβ₂
    have e2_N := congrArg (fun x : EllOne ↦ x N) hαβ₂
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecV2EllOne_apply, vecV3EllOne_apply, vecV4EllOne_apply] at e2_0 e2_N
    obtain ⟨hα₂, hβ₂⟩ := hpos_of_eq (a' 0) (a' N) α₂ β₂ (ha' 0) e2_0 e2_N hnum2_a hnum2_b
    exact ⟨⟨α₁, β₁, hα₁, hβ₁, hαβ₁.symm⟩, ⟨α₂, β₂, hα₂, hβ₂, hαβ₂.symm⟩⟩
  have hv12_in : v₁ ∈ OpenAngle v₃ v₄ ∧ v₂ ∈ OpenAngle v₃ v₄ := by
    rcases deltaAt_eq_zero_inf_dichotomy hp hp' hdelta with hprop | hsm | hsa
    · refine hnoninc_both p p' hp hp' hsum hsum' hdelta (fun i j _ ↦ ?_)
      rw [div_le_div_iff₀ (hp' j) (hp' i)]; linarith [hprop j i]
    · have hswap := hnoninc_both p' p hp' hp hsum' hsum
        (fun i hi ↦ by rw [deltaAt_swap, hdelta i hi, neg_zero])
        (fun i j hij ↦ by
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · have h1 := hsm hlt; rw [div_lt_div_iff₀ (hp' i) (hp' j)] at h1
            rw [div_le_div_iff₀ (hp j) (hp i)]; linarith)
      rw [vecV3EllOne_swap hp₀ hp'₀ hsum hsum', vecV4EllOne_swap hp₀ hp'₀ hsum hsum'] at hswap
      exact ⟨hswap.2, hswap.1⟩
    · refine hnoninc_both p p' hp hp' hsum hsum' hdelta (fun i j hij ↦ ?_)
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hsa hlt)
  have heq_angle : AreaAttainableEllOne p p' = OpenAngle v₃ v₄ := by
    apply Set.Subset.antisymm
    · rw [areaAttainableEllOne_eq_union hp₀ hp'₀ hsum hsum' hP hP']
      rcases hv12_in.1 with ⟨α₁, β₁, hα₁, hβ₁, hv₁⟩
      rcases hv12_in.2 with ⟨α₂, β₂, hα₂, hβ₂, hv₂⟩
      dsimp [v₁, v₂, v₃, v₄] at hv₁ hv₂ ⊢
      rintro x ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) | ⟨a, b, c, ha, hb, hc, rfl⟩)
      · exact ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, by positivity, by positivity,
          by rw [hv₁, hv₂]; module⟩
      · exact ⟨a * α₁ + b * α₂ + c, a * β₁ + b * β₂, by positivity, by positivity,
          by rw [hv₁, hv₂]; module⟩
      · exact ⟨a * α₁ + b * α₂, a * β₁ + b * β₂ + c, by positivity, by positivity,
          by rw [hv₁, hv₂]; module⟩
    · rw [areaAttainableEllOne_eq_union hp₀ hp'₀ hsum hsum' hP hP']
      exact openAngle_subset_union_trihedral hP' hP
        (vecV3EllOne_add_vecV4EllOne hp₀ hp'₀ hsum hsum')
  have hangle_sub_span :
      OpenAngle v₃ v₄ ⊆ (Submodule.span ℝ ({v₃, v₄} : Set EllOne) : Set EllOne) := by
    rintro x ⟨a, b, _, _, rfl⟩
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  refine ⟨heq_angle, linearIndependent_vecV34EllOne hp hp' hsum hsum', ?_, ?_⟩
  · intro hnprop; have hsp := subspace5EllOne_eq_span hp hp' hsum hsum' hdelta hnprop
    exact ⟨linearIndependent_hyperplane5FormEllOne hp hp' hdelta hnprop,
      by rw [heq_angle, hsp]; exact hangle_sub_span, hsp,
      by rw [hsp]; exact finrank_span_vecV34EllOne hp hp' hsum hsum'⟩
  · intro hprop; have hsp := subspace6EllOne_eq_span hp hp' hsum hsum' hdelta hprop
    exact ⟨linearIndependent_hyperplane6FormEllOne hp,
      by rw [heq_angle, hsp]; exact hangle_sub_span, hsp,
      by rw [hsp]; exact finrank_span_vecV34EllOne hp hp' hsum hsum'⟩

/-! ### Natural linear embedding `ℝ^n → ℓ¹` -/

/-- Natural linear embedding `EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EllOne` by zero-extension
(`main.tex`, lines 464–466). -/
noncomputable def embedFinToEllOne {n : ℕ} : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EllOne where
  toFun x := ⟨extendFin (⇑x),
    (memℓp_zero ((Finset.range n).finite_toSet.subset fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra hlt
      exact hj (extendFin_ge (⇑x) (Nat.not_lt.mp hlt)))).of_exponent_ge zero_le_one⟩
  map_add' x y := by ext j; exact extendFin_ofLp_add x y j
  map_smul' c x := by ext j; exact extendFin_ofLp_smul c x j

@[simp]
theorem embedFinToEllOne_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    embedFinToEllOne x j = extendFin (⇑x) j := rfl

theorem embedFinToEllOne_injective (n : ℕ) : Function.Injective (@embedFinToEllOne n) := by
  intro x y hxy; ext i
  simpa only [embedFinToEllOne_apply, extendFin_lt _ i.2] using
    congrArg (fun z : EllOne ↦ z i.1) hxy

theorem summable_extendFin {n : ℕ} (f : Fin n → ℝ) : Summable (extendFin f) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦
    extendFin_ge f (by simp only [Finset.mem_range, not_lt] at hj; exact hj)

theorem tsum_extendFin {n : ℕ} (f : Fin n → ℝ) :
    ∑' j : ℕ, extendFin f j = ∑ j : Fin n, f j := by
  rw [tsum_eq_sum (s := Finset.range n)
    (fun j hj ↦ extendFin_ge f (by simp only [Finset.mem_range, not_lt] at hj; exact hj))]
  symm; refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr j.2
  · intro j₁ _ j₂ _ h; exact Fin.ext h
  · intro m hm; exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
  · intro j _; rw [extendFin_lt f j.2]

theorem tsum_extendFin_nat_add {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑' m : ℕ, extendFin f (i.1 + m)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), f j := by
  rw [tsum_eq_sum (s := Finset.range (n - i.1))
    (fun m hm ↦ extendFin_ge f (by simp only [Finset.mem_range, not_lt] at hm; omega))]
  symm; refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ) - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val] at hj; exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val] at hj₁ hj₂; exact Fin.ext (by omega)
  · intro m hm; have hm' := Finset.mem_range.mp hm
    refine ⟨⟨i.1 + m, by omega⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val] at hj
    have hid : i.1 + ((j : ℕ) - i.1) = (j : ℕ) := by omega
    rw [hid, extendFin_lt f j.2]

theorem extendFin_nonneg_of_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (j : ℕ) :
    0 ≤ extendFin p j := by
  by_cases hj : j < n
  · rw [extendFin_lt p hj]; exact le_of_lt (hp _)
  · rw [extendFin_ge p (Nat.not_lt.mp hj)]

theorem embedFinToEllOne_vecV1Fin {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    embedFinToEllOne (vecV1Fin p) =
      vecV1EllOne (extendFin_nonneg_of_pos hp) (summable_extendFin p) := by ext j; rfl

theorem embedFinToEllOne_vecV2Fin {n : ℕ} {p' : Fin n → ℝ} (hp' : ∀ i, 0 < p' i) :
    embedFinToEllOne (vecV2Fin p') =
      vecV2EllOne (extendFin_nonneg_of_pos hp') (summable_extendFin p') := by ext j; rfl

theorem embedFinToEllOne_vecV3Fin {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    embedFinToEllOne (vecV3Fin p p') =
      vecV3EllOne (extendFin_nonneg_of_pos hp) (extendFin_nonneg_of_pos hp')
        (summable_extendFin p) (summable_extendFin p') := by
  ext j; exact congrFun (extendFin_vecV3Fin p p') j

theorem embedFinToEllOne_vecV4Fin {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    embedFinToEllOne (vecV4Fin p p') =
      vecV4EllOne (extendFin_nonneg_of_pos hp) (extendFin_nonneg_of_pos hp')
        (summable_extendFin p) (summable_extendFin p') := by
  ext j
  by_cases hj : j < n
  · rw [embedFinToEllOne_apply, extendFin_lt _ hj, vecV4Fin_apply, vecV4EllOne_apply,
      suffixWeightInf_def, suffixWeight_def, extendFin_lt p hj, extendFin_lt p' hj,
      tsum_extendFin_nat_add p ⟨j, hj⟩, tsum_extendFin_nat_add p' ⟨j, hj⟩]
  · rw [embedFinToEllOne_apply, extendFin_ge _ (Nat.not_lt.mp hj), vecV4EllOne_apply,
      suffixWeightInf_def, extendFin_ge p (Nat.not_lt.mp hj), extendFin_ge p' (Nat.not_lt.mp hj)]
    ring

theorem subdivPointInf_extendFin_le {n : ℕ} (X Y : E2) (p : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    subdivPointInf X Y (extendFin p) k = subdivPoint X Y p ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hsum : ∑ j ∈ Finset.range k, extendFin p j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), p j := by
    symm; refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm; have hm' := Finset.mem_range.mp hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm'
    · intro j _; rw [extendFin_lt p j.2]
  simp only [subdivPointInf_def, subdivPoint_def, hsum, tsum_extendFin]

theorem subdivPointInf_extendFin_ge {n : ℕ} (X Y : E2) (p : Fin n → ℝ)
    (hp : ∑ j : Fin n, p j ≠ 0) {k : ℕ} (hk : n ≤ k) :
    subdivPointInf X Y (extendFin p) k = Y := by
  have hsum : ∑ j ∈ Finset.range k, extendFin p j = ∑' j : ℕ, extendFin p j := by
    rw [tsum_eq_sum (s := Finset.range n)
      (fun j hj ↦ extendFin_ge p (by simp only [Finset.mem_range, not_lt] at hj; exact hj))]
    symm; exact Finset.sum_subset (Finset.range_mono hk)
      (fun j _ hj ↦ extendFin_ge p (by simp only [Finset.mem_range, not_lt] at hj; exact hj))
  rw [subdivPointInf_def, hsum, tsum_extendFin, div_self hp, one_smul, add_sub_cancel]

theorem extendFin_stripAreaVec {n : ℕ} [NeZero n] (A B C D : E2) {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    extendFin (⇑(stripAreaVec A B C D p p')) =
      stripAreaInf A B C D (extendFin p) (extendFin p') := by
  have hP : ∑ j : Fin n, p j ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩)
  have hP' : ∑ j : Fin n, p' j ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩)
  ext j
  by_cases hj : j < n
  · rw [extendFin_lt _ hj, stripAreaVec_apply, stripArea_def, stripAreaInf_def,
      subdivPointInf_extendFin_le A B p (Nat.le_of_lt hj),
      subdivPointInf_extendFin_le A B p hj,
      subdivPointInf_extendFin_le D C p' hj,
      subdivPointInf_extendFin_le D C p' (Nat.le_of_lt hj)]; rfl
  · have hge : n ≤ j := Nat.not_lt.mp hj
    rw [extendFin_ge _ hge, stripAreaInf_def,
      subdivPointInf_extendFin_ge A B p hP hge,
      subdivPointInf_extendFin_ge A B p hP (by omega),
      subdivPointInf_extendFin_ge D C p' hP' (by omega),
      subdivPointInf_extendFin_ge D C p' hP' hge,
      quadArea_def]; simp [planarDet_def]

/-- Natural embedding reduction (`main.tex`, lines 464–466): for `n ≥ 1` and positive tuples
`p, p' : Fin n → ℝ`, a point `x ∈ EuclideanSpace ℝ (Fin n)` lies in `AreaAttainableFin n p p'`
if and only if `embedFinToEllOne x` lies in `AreaAttainableEllOne (extendFin p) (extendFin p')`. -/
theorem areaAttainableFin_iff_embedFinToEllOne {n : ℕ} [NeZero n] {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ AreaAttainableFin n p p' ↔
      embedFinToEllOne x ∈ AreaAttainableEllOne (extendFin p) (extendFin p') := by
  have hP : 0 < ∑' j, extendFin p j := by
    rw [tsum_extendFin]
    exact Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < ∑' j, extendFin p' j := by
    rw [tsum_extendFin]
    exact Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  rw [areaAttainableEllOne_iff_subdivPointInf (extendFin_nonneg_of_pos hp)
    (extendFin_nonneg_of_pos hp') (summable_extendFin p) (summable_extendFin p') hP hP'
    (embedFinToEllOne x)]
  simp only [areaAttainableFin_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hconv, rfl⟩
    exact ⟨A, B, C, D, hconv, (extendFin_stripAreaVec A B C D hp hp').symm⟩
  · rintro ⟨A, B, C, D, hconv, hx⟩
    refine ⟨A, B, C, D, hconv, ?_⟩
    apply embedFinToEllOne_injective n; ext j
    rw [embedFinToEllOne_apply, extendFin_stripAreaVec A B C D hp hp', hx, embedFinToEllOne_apply]

end Papers.arxiv_2305_13070
