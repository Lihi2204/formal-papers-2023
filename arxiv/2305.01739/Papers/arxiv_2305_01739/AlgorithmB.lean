module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.GVFHomological

/-!
# Repaired Algorithm B and Unconditional Normalization in `𝒜`

This module formalizes the level-by-level normal form computation in the generalized formal vector
field space `𝒜` (repaired Algorithm B), its Lie-isomorphism correspondence with repaired Algorithm A
on `admissibleGVFSubalgebra`, the unconditional formal Lie exponential `gvfExpAd`, and the
unconditional level normal form theorem on all of `𝒜`.

## Main declarations

- `Papers.arxiv_2305_01739.algBLevelTerm`, `Papers.arxiv_2305_01739.algBStep`,
  `Papers.arxiv_2305_01739.algBRunAux`, `Papers.arxiv_2305_01739.algBRun`: repaired Algorithm B
  in `𝒜`, admissibility invariance, and Lie-isomorphism correspondence `toParamFieldEquiv_algBRun`
  with repaired Algorithm A.
- `Papers.arxiv_2305_01739.gvfExpAd`, `Papers.arxiv_2305_01739.gvf_th_nf`,
  `Papers.arxiv_2305_01739.gvfExactSeq`,
  `Papers.arxiv_2305_01739.isGVFLevelNormalFormUpTo_algBRun`: unconditional Lie exponential in
  `𝒜`, single-step level normalization, exact agreement with `algBRun` up to level `m`, and
  unconditional level normal form theorem for every `Ltilde`.
- `Papers.arxiv_2305_01739.algBPrintedStep`,
  `Papers.arxiv_2305_01739.errata_algB_printed_step_counterexample`: literal printed
  Algorithm B update and explicit 2D counterexample on `LtildeEx` at `m = 2`.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v2`, Section 4):
  Repaired Algorithm B (`algBLevelTerm`, `algBStep`, `algBRunAux`, `algBRun`),
  `toParamFieldEquiv_algBRun`, unconditional Lie exponential `gvfExpAd`, `gvf_th_nf`, and
  `isGVFLevelNormalFormUpTo_algBRun`.

## Formalization Notes

- In Algorithm B (`main.tex` lines 1130--1137), step (ii) omits `i = 0` (`\hat\alpha_r`) and
  `s ≤ k < r`, and step (iii) overwrites `\hat\alpha_r` with `\hat\xi_r`
  (`algBPrintedStep`, witnessed by `errata_algB_printed_step_counterexample`); `algBStep` repairs
  this over all `0 ≤ k ≤ r`, `i * s + k = r`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Repaired Algorithm B and correspondence with Algorithm A -/

section AlgorithmB

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

/-- Repaired level-`r` update at step `s` of Algorithm B in `𝒜`, summing over all `0 ≤ k ≤ r` and
`0 ≤ i ≤ r` with `i * s + k = r`. -/
def algBLevelTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (α : GeneralizedVectorField Ltilde K) (r : ℕ) : GeneralizedVectorField Ltilde K :=
  ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
    (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K)
        (gvfHomolStepGen Ltilde lam s α))^[i]) (gvfLevelProj Ltilde k α)) else 0

/-- Definitional unfolding of `algBLevelTerm`. -/
theorem algBLevelTerm_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (α : GeneralizedVectorField Ltilde K) (r : ℕ) :
    algBLevelTerm Ltilde lam s α r =
      ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K)
            (gvfHomolStepGen Ltilde lam s α))^[i]) (gvfLevelProj Ltilde k α)) else 0 := rfl

theorem algBLevelTerm_mem_gvfLevelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : GeneralizedVectorField Ltilde K) (r : ℕ) :
    algBLevelTerm Ltilde lam s α r ∈ gvfLevelSubmodule Ltilde r := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_
  split_ifs with heq
  · rw [← heq]
    exact Submodule.smul_mem _ _ (iterate_ad_mem_gvfLevelSubmodule
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s α)
      (gvfLevelProj_mem_gvfLevelSubmodule Ltilde k α) i)
  · exact Submodule.zero_mem _

/-- Repaired step `s` of Algorithm B in `𝒜` truncated at level `m`. -/
def algBStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (α : GeneralizedVectorField Ltilde K) : GeneralizedVectorField Ltilde K :=
  ∑ r ∈ Finset.range (m + 1), algBLevelTerm Ltilde lam s α r

/-- Definitional unfolding of `algBStep`. -/
theorem algBStep_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    algBStep Ltilde lam m s α = ∑ r ∈ Finset.range (m + 1), algBLevelTerm Ltilde lam s α r := rfl

@[simp] theorem gvfLevelProj_algBStep_of_le (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    {m r : ℕ} (hrm : r ≤ m) (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfLevelProj Ltilde r (algBStep Ltilde lam m s α) = algBLevelTerm Ltilde lam s α r := by
  rw [algBStep, map_sum, Finset.sum_eq_single r]
  · exact gvfLevelProj_eq_self_of_mem (algBLevelTerm_mem_gvfLevelSubmodule Ltilde lam s α r)
  · intro t _ htr
    exact gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne r t htr.symm
      (algBLevelTerm_mem_gvfLevelSubmodule Ltilde lam s α t)
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hn

theorem gvfLevelProj_algBStep_of_gt (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    {m r : ℕ} (hmr : m < r) (s : ℕ) (α : GeneralizedVectorField Ltilde K) :
    gvfLevelProj Ltilde r (algBStep Ltilde lam m s α) = 0 := by
  rw [algBStep, map_sum]
  exact Finset.sum_eq_zero fun t ht ↦ gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne r t
    (by have := Finset.mem_range.mp ht; omega)
    (algBLevelTerm_mem_gvfLevelSubmodule Ltilde lam s α t)

/-- Helper recursion running repaired Algorithm B for steps `1, ..., k` with truncation `m`. -/
def algBRunAux (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ) :
    ℕ → GeneralizedVectorField Ltilde K → GeneralizedVectorField Ltilde K
  | 0, α => ∑ r ∈ Finset.range (m + 1), gvfLevelProj Ltilde r α
  | k + 1, α => algBStep Ltilde lam m (k + 1) (algBRunAux Ltilde lam m k α)

/-- Base step (`k = 0`) of `algBRunAux`. -/
theorem algBRunAux_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    algBRunAux Ltilde lam m 0 α = ∑ r ∈ Finset.range (m + 1), gvfLevelProj Ltilde r α := rfl

/-- Inductive step (`k + 1`) of `algBRunAux`. -/
theorem algBRunAux_succ (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m k : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    algBRunAux Ltilde lam m (k + 1) α =
      algBStep Ltilde lam m (k + 1) (algBRunAux Ltilde lam m k α) := rfl

/-- Full run of repaired Algorithm B in `𝒜` for `s = 1, ..., m`. -/
def algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (α : GeneralizedVectorField Ltilde K) : GeneralizedVectorField Ltilde K :=
  algBRunAux Ltilde lam m m α

/-- Definitional unfolding of `algBRun`. -/
theorem algBRun_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    algBRun Ltilde lam m α = algBRunAux Ltilde lam m m α := rfl

theorem algBLevelTerm_mem_admissible (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) {α : GeneralizedVectorField Ltilde K}
    (hα : α ∈ admissibleGVFSubalgebra (F := K) Ltilde) (r : ℕ) :
    algBLevelTerm Ltilde lam s α r ∈ admissibleGVFSubalgebra (F := K) Ltilde := by
  refine Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun k _ ↦
    Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun i _ ↦ ?_
  split_ifs
  · exact (admissibleGVFSubalgebra (F := K) Ltilde).smul_mem _
      ((hα.gvfHomolStepGen lam s).iterate_ad (hα.gvfLevelProj k) i)
  · exact isAdmissibleGVF_zero Ltilde

theorem algBStep_mem_admissible (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) {α : GeneralizedVectorField Ltilde K}
    (hα : α ∈ admissibleGVFSubalgebra (F := K) Ltilde) :
    algBStep Ltilde lam m s α ∈ admissibleGVFSubalgebra (F := K) Ltilde :=
  Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun r _ ↦
    algBLevelTerm_mem_admissible Ltilde lam s hα r

theorem algBRunAux_mem_admissible (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m k : ℕ) {α : GeneralizedVectorField Ltilde K}
    (hα : α ∈ admissibleGVFSubalgebra (F := K) Ltilde) :
    algBRunAux Ltilde lam m k α ∈ admissibleGVFSubalgebra (F := K) Ltilde := by
  induction k with
  | zero =>
    exact Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun r _ ↦
      hα.gvfLevelProj r
  | succ k ih => exact algBStep_mem_admissible Ltilde lam m (k + 1) ih

theorem algBRun_mem_admissible (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) {α : GeneralizedVectorField Ltilde K}
    (hα : α ∈ admissibleGVFSubalgebra (F := K) Ltilde) :
    algBRun Ltilde lam m α ∈ admissibleGVFSubalgebra (F := K) Ltilde :=
  algBRunAux_mem_admissible Ltilde lam m m hα

omit [CharZero K] in
private lemma coe_admissible_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (f : ι → admissibleGVFSubalgebra (F := K) Ltilde) :
    (∑ i ∈ s, f i : admissibleGVFSubalgebra (F := K) Ltilde).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

omit [CharZero K] in
private lemma toParamFieldEquiv_iterate_ad (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (b f : admissibleGVFSubalgebra (F := K) Ltilde) (i : ℕ) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[i]) f.1,
          b.2.iterate_ad f.2 i⟩ =
      ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde)
        (toParamFieldEquiv (F := K) Ltilde b))^[i])
        (toParamFieldEquiv (F := K) Ltilde f) := by
  have hcoe_val : ∀ k : ℕ,
      ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[k]) f.1 =
        (((LieAlgebra.ad K (admissibleGVFSubalgebra (F := K) Ltilde) b)^[k]) f).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ih]
  rw [show (⟨((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[i]) f.1,
        b.2.iterate_ad f.2 i⟩ : admissibleGVFSubalgebra (F := K) Ltilde) =
      ((LieAlgebra.ad K (admissibleGVFSubalgebra (F := K) Ltilde) b)^[i]) f from
    Subtype.ext (hcoe_val i)]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, LieEquiv.map_lie, ih]

theorem toParamFieldEquiv_algBLevelTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) (r : ℕ) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨algBLevelTerm Ltilde lam s α.1 r, algBLevelTerm_mem_admissible Ltilde lam s α.2 r⟩ =
      algALevelTerm Ltilde lam s (toParamFieldEquiv (F := K) Ltilde α) r := by
  let b : admissibleGVFSubalgebra (F := K) Ltilde :=
    ⟨gvfHomolStepGen Ltilde lam s α.1, α.2.gvfHomolStepGen lam s⟩
  let term (k i : ℕ) : admissibleGVFSubalgebra (F := K) Ltilde :=
    if i * s + k = r then (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      ⟨((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[i])
          (gvfLevelProj Ltilde k α.1),
        b.2.iterate_ad (α.2.gvfLevelProj k) i⟩ else 0
  have hsub : (⟨algBLevelTerm Ltilde lam s α.1 r,
        algBLevelTerm_mem_admissible Ltilde lam s α.2 r⟩ :
          admissibleGVFSubalgebra (F := K) Ltilde) =
      ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), term k i := by
    apply Subtype.ext
    rw [coe_admissible_sum]
    change algBLevelTerm Ltilde lam s α.1 r = _
    rw [algBLevelTerm_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_admissible_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [term]
    split_ifs <;> rfl
  rw [hsub, map_sum, algALevelTerm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  split_ifs with heq
  · rw [map_smul,
      toParamFieldEquiv_iterate_ad Ltilde b ⟨gvfLevelProj Ltilde k α.1, α.2.gvfLevelProj k⟩ i,
      toParamFieldEquiv_gvfHomolStepGen, ← levelProj_toParamFieldEquiv]
  · exact map_zero (toParamFieldEquiv (F := K) Ltilde)

/-- Equivalence between `algBStep` and `algAStep` under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_algBStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨algBStep Ltilde lam m s α.1, algBStep_mem_admissible Ltilde lam m s α.2⟩ =
      algAStep Ltilde lam m s (toParamFieldEquiv (F := K) Ltilde α) := by
  have hsub : (⟨algBStep Ltilde lam m s α.1, algBStep_mem_admissible Ltilde lam m s α.2⟩ :
        admissibleGVFSubalgebra (F := K) Ltilde) =
      ∑ r ∈ Finset.range (m + 1),
        ⟨algBLevelTerm Ltilde lam s α.1 r, algBLevelTerm_mem_admissible Ltilde lam s α.2 r⟩ :=
    Subtype.ext (by rw [coe_admissible_sum]; rfl)
  rw [hsub, map_sum, algAStep_def]
  exact Finset.sum_congr rfl fun r _ ↦ toParamFieldEquiv_algBLevelTerm Ltilde lam s α r

theorem toParamFieldEquiv_algBRunAux (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m k : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨algBRunAux Ltilde lam m k α.1, algBRunAux_mem_admissible Ltilde lam m k α.2⟩ =
      algARunAux Ltilde lam m k (toParamFieldEquiv (F := K) Ltilde α) := by
  induction k with
  | zero =>
    have hsub : (⟨algBRunAux Ltilde lam m 0 α.1,
          algBRunAux_mem_admissible Ltilde lam m 0 α.2⟩ :
            admissibleGVFSubalgebra (F := K) Ltilde) =
        ∑ r ∈ Finset.range (m + 1), ⟨gvfLevelProj Ltilde r α.1, α.2.gvfLevelProj r⟩ :=
      Subtype.ext (by rw [coe_admissible_sum]; rfl)
    rw [hsub, map_sum, algARunAux_zero]
    exact Finset.sum_congr rfl fun r _ ↦ (levelProj_toParamFieldEquiv Ltilde r α).symm
  | succ k ih =>
    rw [algARunAux_succ, ← ih]
    exact toParamFieldEquiv_algBStep Ltilde lam m (k + 1)
      ⟨algBRunAux Ltilde lam m k α.1, algBRunAux_mem_admissible Ltilde lam m k α.2⟩

/-- Exact Lie-isomorphism correspondence between Algorithm B in `𝒜` and Algorithm A in `M`. -/
theorem toParamFieldEquiv_algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨algBRun Ltilde lam m α.1, algBRun_mem_admissible Ltilde lam m α.2⟩ =
      algARun Ltilde lam m (toParamFieldEquiv (F := K) Ltilde α) :=
  toParamFieldEquiv_algBRunAux Ltilde lam m m α

/-! ### 2. Unconditional Lie exponential `gvfExpAd` and normalization in `𝒜` -/

/-- Formal Lie exponential series `\sum_{k=0}^\infty \frac{1}{k!} (\mathrm{ad}\, b)^k f` in
`GeneralizedVectorField Ltilde K` for `b ∈ gvfLevelGeSubmodule Ltilde 1`, evaluated
coefficientwise up to `k = μ.degree`. -/
def gvfExpAd {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (b f : GeneralizedVectorField Ltilde K)
    (_hb : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1) : GeneralizedVectorField Ltilde K :=
  ⟨fun j μ ↦ ∑ k ∈ Finset.range (μ.degree + 1),
    (algebraMap ℚ K (k.factorial : ℚ)⁻¹) *
      coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[k]) f) μ j⟩

@[simp, grind =] theorem coeffVec_gvfExpAd {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : GeneralizedVectorField Ltilde K) (hb : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1)
    (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfExpAd b f hb) μ = ∑ k ∈ Finset.range (μ.degree + 1),
      (algebraMap ℚ K (k.factorial : ℚ)⁻¹) •
        coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[k]) f) μ := by
  ext j
  change (∑ k ∈ Finset.range (μ.degree + 1),
      (algebraMap ℚ K (k.factorial : ℚ)⁻¹) *
        coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[k]) f) μ j) = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

theorem coeffVec_gvfExpAd_eq_sum_of_le {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : GeneralizedVectorField Ltilde K) (hb : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1)
    {μ : Fin ℓ →₀ ℕ} {N : ℕ} (hμN : μ.degree ≤ N) :
    coeffVec (gvfExpAd b f hb) μ = ∑ k ∈ Finset.range (N + 1),
      (algebraMap ℚ K (k.factorial : ℚ)⁻¹) •
        coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[k]) f) μ := by
  rw [coeffVec_gvfExpAd]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hμN)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hmem : ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[k]) f ∈
      gvfLevelGeSubmodule (F := K) Ltilde (k * 1 + 0) :=
    iterate_ad_mem_gvfLevelGeSubmodule hb
      (by rw [gvfLevelGeSubmodule_zero]; trivial) k
  rw [mul_one, add_zero] at hmem
  rw [hmem μ hk, smul_zero]

omit [CharZero K] in
private lemma sub_sum_gvfLevelProj_mem_gvfLevelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (f : GeneralizedVectorField Ltilde K) (r : ℕ) :
    f - ∑ k ∈ Finset.range (r + 1), gvfLevelProj Ltilde k f ∈
      gvfLevelGeSubmodule (F := K) Ltilde (r + 1) := by
  rw [mem_gvfLevelGeSubmodule_iff_gvfLevelProj]; intro t ht
  rw [map_sub, map_sum, Finset.sum_eq_single t]
  · rw [gvfLevelProj_gvfLevelProj, ite_eq_left rfl, sub_self]
  · intro k _ hkt; rw [gvfLevelProj_gvfLevelProj, ite_eq_right hkt.symm]
  · intro hn; exact absurd (Finset.mem_range.mpr ht) hn

omit [CharZero K] in
private lemma iterate_ad_gvf_add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b u v : GeneralizedVectorField Ltilde K) (i : ℕ) :
    ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) (u + v) =
      ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) u +
        ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) v := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]

omit [CharZero K] in
private lemma iterate_ad_gvf_sum {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {ι : Type*}
    (b : GeneralizedVectorField Ltilde K) (s : Finset ι)
    (g : ι → GeneralizedVectorField Ltilde K) (i : ℕ) :
    ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) (∑ k ∈ s, g k) =
      ∑ k ∈ s, ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) (g k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_ad_gvf_add, ih]

/-- Exact level-`r` projection of `gvfExpAd b f hb1` when `b ∈ gvfLevelSubmodule Ltilde s`,
holding unconditionally for every `Ltilde` and every `f : GeneralizedVectorField`. -/
theorem gvfLevelProj_gvfExpAd (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ}
    (b f : GeneralizedVectorField Ltilde K) (hb1 : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1)
    (hbs : b ∈ gvfLevelSubmodule (F := K) Ltilde s) (r : ℕ) :
    gvfLevelProj Ltilde r (gvfExpAd b f hb1) =
      ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i])
            (gvfLevelProj Ltilde k f)) else 0 := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfLevelProj, coeffVec_sum]
  by_cases hμr : μ.degree = r
  · rw [ite_eq_left hμr, coeffVec_gvfExpAd_eq_sum_of_le b f hb1 (le_of_eq hμr)]
    set fLo := ∑ k ∈ Finset.range (r + 1), gvfLevelProj Ltilde k f
    set fHi := f - fLo
    have hkillHi : ∀ i : ℕ,
        coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) fHi) μ = 0 :=
      fun i ↦ by
        have hmem := iterate_ad_mem_gvfLevelGeSubmodule
          (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde s hbs)
          (sub_sum_gvfLevelProj_mem_gvfLevelGeSubmodule Ltilde f r) i
        exact hmem μ (by omega)
    have hterm_i : ∀ i : ℕ,
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) f) μ =
        ∑ k ∈ Finset.range (r + 1), if i * s + k = r then
          (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
            coeffVec (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i])
              (gvfLevelProj Ltilde k f)) μ else 0 := fun i ↦ by
      have hlin : ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) f =
          ∑ k ∈ Finset.range (r + 1),
            ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) (gvfLevelProj Ltilde k f) +
          ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) fHi := by
        calc ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) f
            = ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) (fLo + fHi) := by
              rw [add_sub_cancel]
          _ = ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) fLo +
              ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i]) fHi :=
              iterate_ad_gvf_add ..
          _ = _ := by rw [iterate_ad_gvf_sum]
      rw [hlin, coeffVec_add, hkillHi i, add_zero, coeffVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases heq : i * s + k = r
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq]
        have hmem := iterate_ad_mem_gvfLevelSubmodule hbs
          (gvfLevelProj_mem_gvfLevelSubmodule Ltilde k f) i
        rw [hmem μ (by omega), smul_zero]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm_i i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeffVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  · rw [ite_eq_right hμr]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeffVec_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with heq
    · have hmem : ((algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          ((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b)^[i])
            (gvfLevelProj Ltilde k f)) ∈ gvfLevelSubmodule (F := K) Ltilde r := by
        rw [← heq]
        exact (gvfLevelSubmodule (F := K) Ltilde _).smul_mem _
          (iterate_ad_mem_gvfLevelSubmodule hbs
            (gvfLevelProj_mem_gvfLevelSubmodule Ltilde k f) i)
      exact hmem μ hμr
    · exact coeffVec_zero μ

private lemma sum_range_mul_add_eq_zero' {M : Type*} [AddCommMonoid M] (N s k r : ℕ)
    (hnone : ∀ i, i * s + k ≠ r) (g : ℕ → M) :
    (∑ i ∈ Finset.range (N + 1), if i * s + k = r then g i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hnone i)

theorem gvfLevelProj_gvfExpAd_of_lt (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ}
    (b f : GeneralizedVectorField Ltilde K) (hb1 : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1)
    (hbs : b ∈ gvfLevelSubmodule (F := K) Ltilde s) {r : ℕ} (hrs : r < s) :
    gvfLevelProj Ltilde r (gvfExpAd b f hb1) = gvfLevelProj Ltilde r f := by
  rw [gvfLevelProj_gvfExpAd Ltilde b f hb1 hbs r, Finset.sum_eq_single r]
  · rw [sum_range_mul_add_eq (Nat.zero_le r) (fun i ↦ ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · rfl
      · have := Nat.le_mul_of_pos_left s hi; omega, fun h ↦ by subst h; simp⟩)]
    simp
  · intro k hk hkr
    rw [Finset.mem_range] at hk
    exact sum_range_mul_add_eq_zero' r s k r (fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · omega
      · have := Nat.le_mul_of_pos_left s hi; omega) _
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hn

theorem gvfLevelProj_gvfExpAd_self (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ} (hs : 1 ≤ s)
    (b f : GeneralizedVectorField Ltilde K) (hb1 : b ∈ gvfLevelGeSubmodule (F := K) Ltilde 1)
    (hbs : b ∈ gvfLevelSubmodule (F := K) Ltilde s) :
    gvfLevelProj Ltilde s (gvfExpAd b f hb1) =
      gvfLevelProj Ltilde s f + ⁅b, gvfLevelProj Ltilde 0 f⁆ := by
  rw [gvfLevelProj_gvfExpAd Ltilde b f hb1 hbs s, Finset.sum_range_succ',
    sum_range_mul_add_eq hs (fun i ↦ ⟨fun h ↦ by
      rcases lt_trichotomy i 1 with hi0 | rfl | hi2
      · obtain rfl : i = 0 := by omega
        simp at h; omega
      · rfl
      · have := Nat.mul_le_mul_right s hi2; omega, fun h ↦ by subst h; simp⟩),
    Finset.sum_eq_single (s - 1)]
  · rw [Nat.sub_add_cancel hs, sum_range_mul_add_eq (Nat.zero_le s) (fun i ↦ ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · rfl
      · have := Nat.le_mul_of_pos_left s hi; omega, fun h ↦ by subst h; simp⟩)]
    simp [LieAlgebra.ad_apply]
  · intro k hk hks
    rw [Finset.mem_range] at hk
    exact sum_range_mul_add_eq_zero' s s (k + 1) s (fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · omega
      · have := Nat.le_mul_of_pos_left s hi; omega) _
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- Unconditional single-step level-`s` normalization theorem inside `𝒜`. -/
theorem gvf_th_nf (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) {s : ℕ} (hs : 1 ≤ s)
    (α : GeneralizedVectorField Ltilde K) (hα0 : gvfLevelProj Ltilde 0 α = monomial 0 lam)
    (hnf : IsGVFLevelNormalFormUpTo Ltilde lam (s - 1) α) :
    let h_s := gvfHomolStepGen Ltilde lam s α
    have hb1 : h_s ∈ gvfLevelGeSubmodule (F := K) Ltilde 1 :=
      gvfLevelGeSubmodule_antitone Ltilde hs
        (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde s
          (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s α))
    let α' := gvfExpAd h_s α hb1
    (∀ r < s, gvfLevelProj Ltilde r α' = gvfLevelProj Ltilde r α) ∧
      gvfLevelProj Ltilde s α' = gvfHomolStepRes Ltilde lam s α ∧
      IsGVFLevelNormalFormUpTo Ltilde lam s α' := by
  intro h_s hb1 α'
  have hlt : ∀ r < s, gvfLevelProj Ltilde r α' = gvfLevelProj Ltilde r α := fun r hr ↦
    gvfLevelProj_gvfExpAd_of_lt Ltilde h_s α hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s α) hr
  have hs_eq : gvfLevelProj Ltilde s α' = gvfHomolStepRes Ltilde lam s α := by
    have hlie : ⁅h_s, gvfLevelProj Ltilde 0 α⁆ =
        -(gvfLevelProj Ltilde s α - gvfHomolStepRes Ltilde lam s α) := by
      rw [hα0, ← lie_skew, lie_monomial_zero_gvfHomolStepGen]
    rw [gvfLevelProj_gvfExpAd_self Ltilde hs h_s α hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam s α), hlie]
    abel
  refine ⟨hlt, hs_eq, fun μ h1 hμs hnr ↦ ?_⟩
  by_cases hμeq : μ.degree = s
  · have hc := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w μ) hs_eq
    rwa [coeffVec_gvfLevelProj, ite_eq_left hμeq, coeffVec_gvfHomolStepRes,
      ite_eq_right fun h ↦ hnr h.2] at hc
  · have hc := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w μ)
      (hlt μ.degree (lt_of_le_of_ne hμs hμeq))
    rw [coeffVec_gvfLevelProj, coeffVec_gvfLevelProj, ite_eq_left rfl, ite_eq_left rfl] at hc
    rw [hc]
    exact hnf μ h1 (by omega) hnr

/-- Sequential exact Lie normalization in `𝒜`. -/
def gvfExactSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) :
    ℕ → GeneralizedVectorField Ltilde K → GeneralizedVectorField Ltilde K
  | 0, α => α
  | k + 1, α =>
    let αk := gvfExactSeq Ltilde lam k α
    let hk := gvfHomolStepGen Ltilde lam (k + 1) αk
    have hb1 : hk ∈ gvfLevelGeSubmodule (F := K) Ltilde 1 :=
      gvfLevelGeSubmodule_antitone Ltilde (Nat.succ_pos k)
        (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde (k + 1)
          (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam (k + 1) αk))
    gvfExpAd hk αk hb1

omit [CharZero K] in
private lemma gvfHomolStepGen_congr_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) {u v : GeneralizedVectorField Ltilde K}
    (huv : gvfLevelProj Ltilde s u = gvfLevelProj Ltilde s v) :
    gvfHomolStepGen Ltilde lam s u = gvfHomolStepGen Ltilde lam s v := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfHomolStepGen, coeffVec_gvfHomolStepGen]
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w μ) huv
    rw [coeffVec_gvfLevelProj, coeffVec_gvfLevelProj, ite_eq_left hc.1, ite_eq_left hc.1] at h
    rw [h]
  · rw [ite_eq_right hc, ite_eq_right hc]

private lemma algBLevelTerm_congr_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s r : ℕ) {u v : GeneralizedVectorField Ltilde K}
    (huv : ∀ t ≤ max r s, gvfLevelProj Ltilde t u = gvfLevelProj Ltilde t v) :
    algBLevelTerm Ltilde lam s u r = algBLevelTerm Ltilde lam s v r := by
  have hg := gvfHomolStepGen_congr_gvfLevelProj Ltilde lam s (huv s (le_max_right r s))
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hg, huv k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (le_max_left r s))]

/-- At every step `k ≤ m`, `algBRunAux` agrees with `gvfExactSeq` at all levels `r ≤ m`. -/
theorem gvfLevelProj_algBRunAux_eq_gvfExactSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m : ℕ) :
    ∀ k ≤ m, ∀ (α : GeneralizedVectorField Ltilde K),
      (∀ r ≤ m, gvfLevelProj Ltilde r (algBRunAux Ltilde lam m k α) =
          gvfLevelProj Ltilde r (gvfExactSeq Ltilde lam k α)) ∧
        gvfLevelProj Ltilde 0 (gvfExactSeq Ltilde lam k α) = gvfLevelProj Ltilde 0 α := by
  intro k hk α
  induction k with
  | zero =>
    refine ⟨fun r hrm ↦ ?_, rfl⟩
    simp only [algBRunAux, gvfExactSeq, map_sum]
    rw [Finset.sum_eq_single r]
    · rw [gvfLevelProj_gvfLevelProj, ite_eq_left rfl]
    · intro t _ htr; rw [gvfLevelProj_gvfLevelProj, ite_eq_right htr.symm]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hn
  | succ k ih =>
    obtain ⟨ih_r, ih_0⟩ := ih (Nat.le_of_succ_le hk)
    set u := algBRunAux Ltilde lam m k α
    set v := gvfExactSeq Ltilde lam k α
    have hb1 : gvfHomolStepGen Ltilde lam (k + 1) v ∈ gvfLevelGeSubmodule (F := K) Ltilde 1 :=
      gvfLevelGeSubmodule_antitone Ltilde (Nat.succ_pos k)
        (gvfLevelSubmodule_le_gvfLevelGeSubmodule Ltilde (k + 1)
          (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam (k + 1) v))
    have h0_succ : gvfLevelProj Ltilde 0 (gvfExactSeq Ltilde lam (k + 1) α) =
        gvfLevelProj Ltilde 0 α := by
      change gvfLevelProj Ltilde 0 (gvfExpAd (gvfHomolStepGen Ltilde lam (k + 1) v) v hb1) = _
      rw [gvfLevelProj_gvfExpAd_of_lt Ltilde _ v hb1
        (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam (k + 1) v) (Nat.succ_pos k), ih_0]
    refine ⟨fun r hrm ↦ ?_, h0_succ⟩
    have hcongr := algBLevelTerm_congr_gvfLevelProj Ltilde lam (k + 1) r fun t ht ↦
      ih_r t (le_trans ht (max_le hrm hk))
    rw [algBRunAux, gvfLevelProj_algBStep_of_le Ltilde lam hrm (k + 1) u, hcongr]
    change algBLevelTerm Ltilde lam (k + 1) v r =
      gvfLevelProj Ltilde r (gvfExpAd (gvfHomolStepGen Ltilde lam (k + 1) v) v hb1)
    rw [gvfLevelProj_gvfExpAd Ltilde _ v hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule Ltilde lam (k + 1) v) r]
    rfl

theorem algBRun_eq_gvfExactSeq_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (α : GeneralizedVectorField Ltilde K) {r : ℕ} (hrm : r ≤ m) :
    gvfLevelProj Ltilde r (algBRun Ltilde lam m α) =
      gvfLevelProj Ltilde r (gvfExactSeq Ltilde lam m α) :=
  (gvfLevelProj_algBRunAux_eq_gvfExactSeq Ltilde lam m m le_rfl α).1 r hrm

theorem isGVFLevelNormalFormUpTo_gvfExactSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (k : ℕ) (α : GeneralizedVectorField Ltilde K)
    (hα0 : gvfLevelProj Ltilde 0 α = monomial 0 lam) :
    IsGVFLevelNormalFormUpTo Ltilde lam k (gvfExactSeq Ltilde lam k α) ∧
      gvfLevelProj Ltilde 0 (gvfExactSeq Ltilde lam k α) = gvfLevelProj Ltilde 0 α := by
  induction k with
  | zero => exact ⟨isGVFLevelNormalFormUpTo_zero Ltilde lam α, rfl⟩
  | succ k ih =>
    obtain ⟨ih_nf, ih_0⟩ := ih
    have hth := gvf_th_nf Ltilde lam (Nat.succ_pos k) (gvfExactSeq Ltilde lam k α)
      (ih_0.trans hα0) (by simpa using ih_nf)
    exact ⟨hth.2.2, (hth.1 0 (Nat.succ_pos k)).trans ih_0⟩

/-- **Unconditional level normal form theorem for Algorithm B**: for every matrix `Ltilde` and
every `α : GeneralizedVectorField Ltilde K` with `gvfLevelProj Ltilde 0 α = monomial 0 lam`,
`algBRun Ltilde lam m α` is in normal form up to level `m`. -/
theorem isGVFLevelNormalFormUpTo_algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m : ℕ) (α : GeneralizedVectorField Ltilde K)
    (hα0 : gvfLevelProj Ltilde 0 α = monomial 0 lam) :
    IsGVFLevelNormalFormUpTo Ltilde lam m (algBRun Ltilde lam m α) := by
  have hnf := (isGVFLevelNormalFormUpTo_gvfExactSeq Ltilde lam m α hα0).1
  intro μ h1 hμm hnr
  have hcoeff := congrArg (fun w : GeneralizedVectorField Ltilde K ↦ coeffVec w μ)
    (algBRun_eq_gvfExactSeq_gvfLevelProj Ltilde lam m α hμm)
  rw [coeffVec_gvfLevelProj, coeffVec_gvfLevelProj, ite_eq_left rfl, ite_eq_left rfl] at hcoeff
  rw [hcoeff]
  exact hnf μ h1 hμm hnr

theorem gvfLevelProj_zero_algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    gvfLevelProj Ltilde 0 (algBRun Ltilde lam m α) = gvfLevelProj Ltilde 0 α :=
  (algBRun_eq_gvfExactSeq_gvfLevelProj Ltilde lam m α (Nat.zero_le m)).trans
    (gvfLevelProj_algBRunAux_eq_gvfExactSeq Ltilde lam m m le_rfl α).2

end AlgorithmB

/-! ### 3. Literal printed Algorithm B update and 2D counterexample -/

section PrintedErrata

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

/-- Literal printed update of Algorithm B at step `s` with truncation `m` in `𝒜`: computes `ξ`
over `0 ≤ k ≤ s - 1` and `1 ≤ i ≤ ⌊(m - k)/s⌋`, keeps levels `< s`, sets level `s` to
`gvfHomolStepRes Ltilde lam s α`, and overwrites levels `r ∈ [s + 1, m]` with
`gvfLevelProj Ltilde r ξ`. -/
def algBPrintedStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (α : GeneralizedVectorField Ltilde K) : GeneralizedVectorField Ltilde K :=
  let hs := gvfHomolStepGen Ltilde lam s α
  let gs := gvfHomolStepRes Ltilde lam s α
  let ξ := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
    (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) hs)^[i])
        (gvfLevelProj Ltilde k α))
  (∑ r ∈ Finset.range s, gvfLevelProj Ltilde r α) + gs +
    ∑ r ∈ Finset.Icc (s + 1) m, gvfLevelProj Ltilde r ξ

/-- Definitional unfolding of `algBPrintedStep`. -/
theorem algBPrintedStep_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (α : GeneralizedVectorField Ltilde K) :
    algBPrintedStep Ltilde lam m s α =
      let hs := gvfHomolStepGen Ltilde lam s α
      let gs := gvfHomolStepRes Ltilde lam s α
      let ξ := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) hs)^[i])
            (gvfLevelProj Ltilde k α))
      (∑ r ∈ Finset.range s, gvfLevelProj Ltilde r α) + gs +
        ∑ r ∈ Finset.Icc (s + 1) m, gvfLevelProj Ltilde r ξ := rfl

theorem algBPrintedStep_mem_admissible (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) {α : GeneralizedVectorField Ltilde K}
    (hα : α ∈ admissibleGVFSubalgebra (F := K) Ltilde) :
    algBPrintedStep Ltilde lam m s α ∈ admissibleGVFSubalgebra (F := K) Ltilde := by
  let hs := gvfHomolStepGen Ltilde lam s α
  let ξ := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
    (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) hs)^[i])
        (gvfLevelProj Ltilde k α))
  have hξ : ξ ∈ admissibleGVFSubalgebra (F := K) Ltilde :=
    Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun k _ ↦
      Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun i _ ↦
        (admissibleGVFSubalgebra (F := K) Ltilde).smul_mem _
          ((hα.gvfHomolStepGen lam s).iterate_ad (hα.gvfLevelProj k) i)
  refine (admissibleGVFSubalgebra (F := K) Ltilde).add_mem
    ((admissibleGVFSubalgebra (F := K) Ltilde).add_mem
      (Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun r _ ↦
        hα.gvfLevelProj r)
      (hα.gvfHomolStepRes lam s))
    (Submodule.sum_mem (admissibleGVFSubalgebra (F := K) Ltilde).toSubmodule fun r _ ↦
      hξ.gvfLevelProj r)

/-- Equivalence between `algBPrintedStep` and `algAPrintedStep` under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_algBPrintedStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (m s : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde) :
    toParamFieldEquiv (F := K) Ltilde
        ⟨algBPrintedStep Ltilde lam m s α.1, algBPrintedStep_mem_admissible Ltilde lam m s α.2⟩ =
      algAPrintedStep Ltilde lam m s (toParamFieldEquiv (F := K) Ltilde α) := by
  let b : admissibleGVFSubalgebra (F := K) Ltilde :=
    ⟨gvfHomolStepGen Ltilde lam s α.1, α.2.gvfHomolStepGen lam s⟩
  let gsB : admissibleGVFSubalgebra (F := K) Ltilde :=
    ⟨gvfHomolStepRes Ltilde lam s α.1, α.2.gvfHomolStepRes lam s⟩
  let ξSub : admissibleGVFSubalgebra (F := K) Ltilde :=
    ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
      (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
        ⟨((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[i])
            (gvfLevelProj Ltilde k α.1),
          b.2.iterate_ad (α.2.gvfLevelProj k) i⟩
  have hξ_val : ξSub.1 = ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
      (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
        (((LieAlgebra.ad K (GeneralizedVectorField Ltilde K) b.1)^[i])
          (gvfLevelProj Ltilde k α.1)) := by
    rw [coe_admissible_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_admissible_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hξ_eq : toParamFieldEquiv (F := K) Ltilde ξSub =
      ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde)
            (homolStepGen Ltilde lam s (toParamFieldEquiv (F := K) Ltilde α)))^[i])
            (levelProj Ltilde k (toParamFieldEquiv (F := K) Ltilde α))) := by
    simp only [ξSub, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toParamFieldEquiv_iterate_ad Ltilde b ⟨gvfLevelProj Ltilde k α.1, α.2.gvfLevelProj k⟩ i,
      toParamFieldEquiv_gvfHomolStepGen, ← levelProj_toParamFieldEquiv]
  have hsub : (⟨algBPrintedStep Ltilde lam m s α.1,
        algBPrintedStep_mem_admissible Ltilde lam m s α.2⟩ :
          admissibleGVFSubalgebra (F := K) Ltilde) =
      (∑ r ∈ Finset.range s, ⟨gvfLevelProj Ltilde r α.1, α.2.gvfLevelProj r⟩) + gsB +
        ∑ r ∈ Finset.Icc (s + 1) m,
          ⟨gvfLevelProj Ltilde r ξSub.1, ξSub.2.gvfLevelProj r⟩ := by
    apply Subtype.ext
    change algBPrintedStep Ltilde lam m s α.1 =
      (∑ r ∈ Finset.range s, (⟨gvfLevelProj Ltilde r α.1, α.2.gvfLevelProj r⟩ :
          admissibleGVFSubalgebra (F := K) Ltilde)).1 + gsB.1 +
        (∑ r ∈ Finset.Icc (s + 1) m, (⟨gvfLevelProj Ltilde r ξSub.1,
          ξSub.2.gvfLevelProj r⟩ : admissibleGVFSubalgebra (F := K) Ltilde)).1
    rw [coe_admissible_sum, coe_admissible_sum, algBPrintedStep_def]
    dsimp only
    rw [← hξ_val]
  rw [hsub, map_add, map_add, map_sum, map_sum, algAPrintedStep_def]
  dsimp only
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ (levelProj_toParamFieldEquiv Ltilde r α).symm
    · exact toParamFieldEquiv_gvfHomolStepRes Ltilde lam s α
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← levelProj_toParamFieldEquiv, hξ_eq]

/-- Explicit counterexample on the 2D benchmark `αEx` (`LtildeEx`, `lamEx = ![1, -1]`) at
`m = 2`: running the literal printed Algorithm B update `algBPrintedStep` for `s = 1, 2` omits
`k = s = 1` in Step (ii) at `s = 1`, flipping the resonant normal-form coefficient at `e_0 + e_1`
from the true value `![-1, 0]` (`algBRun`) to `![1, 0]`. -/
theorem errata_algB_printed_step_counterexample :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let αEx := gvfParamSystem (F := ℚ) eqIdxEx LtildeEx lamEx
    let p2 := algBPrintedStep LtildeEx lamEx 2 2 (algBPrintedStep LtildeEx lamEx 2 1 αEx)
    let res2 := algBRun LtildeEx lamEx 2 αEx
    let κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    coeffVec p2 κ = ![1, 0] ∧
      coeffVec res2 κ = ![-1, 0] ∧
      coeffVec p2 κ ≠ coeffVec res2 κ := by
  intro lamEx αEx p2 res2 κ
  let αSub : admissibleGVFSubalgebra (F := ℚ) LtildeEx :=
    ⟨αEx, gvfParamSystem_mem_admissible eqIdxEx LtildeEx isParamExponents_ex lamEx⟩
  let p1Sub : admissibleGVFSubalgebra (F := ℚ) LtildeEx :=
    ⟨algBPrintedStep LtildeEx lamEx 2 1 αEx,
      algBPrintedStep_mem_admissible LtildeEx lamEx 2 1 αSub.2⟩
  let p2Sub : admissibleGVFSubalgebra (F := ℚ) LtildeEx :=
    ⟨p2, algBPrintedStep_mem_admissible LtildeEx lamEx 2 2 p1Sub.2⟩
  let res2Sub : admissibleGVFSubalgebra (F := ℚ) LtildeEx :=
    ⟨res2, algBRun_mem_admissible LtildeEx lamEx 2 αSub.2⟩
  have hp2_T : toParamFieldEquiv (F := ℚ) LtildeEx p2Sub =
      algAPrintedStep LtildeEx lamEx 2 2
        (algAPrintedStep LtildeEx lamEx 2 1
          (paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx)) := by
    rw [show toParamFieldEquiv (F := ℚ) LtildeEx p2Sub =
        algAPrintedStep LtildeEx lamEx 2 2 (toParamFieldEquiv (F := ℚ) LtildeEx p1Sub) from
      toParamFieldEquiv_algBPrintedStep LtildeEx lamEx 2 2 p1Sub,
      show toParamFieldEquiv (F := ℚ) LtildeEx p1Sub =
        algAPrintedStep LtildeEx lamEx 2 1 (toParamFieldEquiv (F := ℚ) LtildeEx αSub) from
      toParamFieldEquiv_algBPrintedStep LtildeEx lamEx 2 1 αSub,
      toParamFieldEquiv_gvfParamSystem]
  have hres2_T : toParamFieldEquiv (F := ℚ) LtildeEx res2Sub =
      algARun LtildeEx lamEx 2
        (paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx) := by
    rw [show toParamFieldEquiv (F := ℚ) LtildeEx res2Sub =
        algARun LtildeEx lamEx 2 (toParamFieldEquiv (F := ℚ) LtildeEx αSub) from
      toParamFieldEquiv_algBRun LtildeEx lamEx 2 αSub,
      toParamFieldEquiv_gvfParamSystem]
  have hA := errata_algA_printed_step_counterexample
  dsimp only at hA
  have hp2_κ : coeffVec p2 κ = ![1, 0] := by
    have h1 := paramVecCoeff_toParamFieldEquiv (F := ℚ) LtildeEx p2Sub κ
    rw [hp2_T] at h1
    exact h1.symm.trans hA.1
  have hres2_κ : coeffVec res2 κ = ![-1, 0] := by
    have h1 := paramVecCoeff_toParamFieldEquiv (F := ℚ) LtildeEx res2Sub κ
    rw [hres2_T] at h1
    exact h1.symm.trans hA.2.2.1
  refine ⟨hp2_κ, hres2_κ, fun h ↦ ?_⟩
  rw [hp2_κ, hres2_κ] at h
  exact absurd (congrFun h 0) (by decide)

end PrintedErrata

end Papers.arxiv_2305_01739
