module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carrier, Valérian Hatey, Jean-Pierre
   Tillich, "Projective Space Stern Decoding and Application to SDitH", arXiv:2312.02607 (v1),
   https://arxiv.org/abs/2312.02607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02607.Defs

/-!
# The $d$-Split Syndrome Decoding Problem, Security Reductions, and SDitH Parameters

This module formalizes Section 6, Section 7, and Appendix A of `arXiv:2312.02607v1`:

1. **Block decomposition and $d$-split syndrome decoding (`blockSlice`, `IsDSplitError`,
   `IsDSplitSyndromeSolution`, `dSplitWeightShell`)**: partitioning vectors in `\mathbb{F}_q^{dm}`
   into `d` blocks of length `m = n / d`, defining `\mathrm{SD}(d, \mathbf{H}, \mathbf{s}, t)`,
   and proving the exact cardinality `\binom{m}{t/d}^d (q - 1)^t` of the $d$-split weight shell
   (`card_dSplitWeightShell`).
2. **Permutation reduction for particular solutions (`card_perms_isDSplitError_eq`,
   `dsplit_particular_reduction_prob`)**: proving that the fraction of coordinate permutations
   `\sigma \in S_{dm}` mapping a fixed weight-`t` vector into a $d$-split vector equals
   `\binom{m}{t/d}^d / \binom{dm}{t}`, establishing
   `\varepsilon_1 \ge (\binom{n/d}{t/d}^d / \binom{n}{t}) \varepsilon_d`.
3. **Multiple-solution security lower bound (`dsplit_multi_solution_bound`,
   `expectedDSplitSolutions`)**: deriving the tighter multi-solution probability inequality
   `p_d \le 1 - (1 - (\binom{n}{t} / \binom{n/d}{t/d}^d)(1 - (1 - p_1)^{1/N_1}))^{N_d}`.
4. **$2$-split projective Stern formulas (`twoSplitInnerPartProb`, `twoSplitOuterTemp`,
   `twoSplitGaussCost`, `twoSplitProjSolutions`, `twoSplitListSize1`, `twoSplitListSize2`)**:
   closed-form expressions from Appendix A and the exact Gaussian elimination summation identity
   `2(n - k - 1) \sum_{i = 1}^{n - k - 1} (n - i + 1) = (n - k - 1)^2 (n + k + 2)`.
5. **SDitH v1.0 and v1.1 parameter sets (`SDitHParams`)**: the twelve NIST Category I, III, and V
   parameter sets over `\mathbb{F}_{256}` and `\mathbb{F}_{251}`.

## Main declarations

* `Papers.«arxiv-2312.02607».blockSlice`, `Papers.«arxiv-2312.02607».IsDSplitError`,
  `Papers.«arxiv-2312.02607».IsDSplitSyndromeSolution`,
  `Papers.«arxiv-2312.02607».dSplitWeightShell`,
  `Papers.«arxiv-2312.02607».card_dSplitWeightShell`.
* `Papers.«arxiv-2312.02607».card_perms_isDSplitError_eq`,
  `Papers.«arxiv-2312.02607».dsplit_particular_reduction_prob`,
  `Papers.«arxiv-2312.02607».expectedDSplitSolutions`,
  `Papers.«arxiv-2312.02607».multiSolutionSuccessProb`,
  `Papers.«arxiv-2312.02607».dsplit_multi_solution_bound`.
* `Papers.«arxiv-2312.02607».twoSplitInnerPartProb`,
  `Papers.«arxiv-2312.02607».twoSplitOuterTemp`,
  `Papers.«arxiv-2312.02607».twoSplitGaussCost`,
  `Papers.«arxiv-2312.02607».twoSplitGaussCost_eq_sum`,
  `Papers.«arxiv-2312.02607».twoSplitProjSolutions`,
  `Papers.«arxiv-2312.02607».twoSplitListSize1`,
  `Papers.«arxiv-2312.02607».twoSplitListSize2`.
* `Papers.«arxiv-2312.02607».SDitHParams`,
  `Papers.«arxiv-2312.02607».sdithV10Params`,
  `Papers.«arxiv-2312.02607».sdithV11Params`.

## Source correspondence

* `arXiv.tex` (`arXiv:2312.02607v1`):
  * Section 6, Notation 6.1, Problem 6.2, Theorems 6.3–6.4, Eqs. (6.1)–(6.5):
    `blockSlice`, `IsDSplitError`, `IsDSplitSyndromeSolution`, `card_dSplitWeightShell`,
    `card_perms_isDSplitError_eq`, `dsplit_particular_reduction_prob`,
    `expectedDSplitSolutions`, `dsplit_multi_solution_bound`.
  * Section 7, Tables 7.1 & 7.3: `SDitHParams`, `sdithV10Params`, `sdithV11Params`.
  * Appendix A, Eqs. (A.1)–(A.6): `twoSplitInnerPartProb`, `twoSplitOuterTemp`,
    `twoSplitGaussCost`, `twoSplitGaussCost_eq_sum`, `twoSplitProjSolutions`,
    `twoSplitListSize1`, `twoSplitListSize2`.

## Formalization notes

See `Papers/arxiv-2312.02607/README.md` (`## Formalization Notes`) regarding the explicit domain
hypothesis `\varepsilon_1 \le r` in Theorem 6.4 (`dsplit_multi_solution_bound`) and the
extraneous exponent `d` on `\binom{n}{t}` in Eq. (6.5) (`N_1`).
-/

@[expose] public section

namespace Papers.arxiv_2312_02607

open Finset Function Matrix TauCeti
open scoped BigOperators

/-! ### 1. Block Slicing & $d$-Split Syndrome Decoding (Notation 6.1, Problem 6.2) -/

section DSplitDefinition

variable {F ρ : Type*}

/-- The `i`-th contiguous block `v_{[i]}` of length `m` of a vector `v : Fin (d * m) → F`
(Notation 6.1, Eq. (6.1)). -/
def blockSlice (d m : ℕ) (v : Fin (d * m) → F) (i : Fin d) : Fin m → F :=
  fun j ↦ v (finProdFinEquiv (i, j))

/-- Definitional expansion of `blockSlice`. -/
theorem blockSlice_def (d m : ℕ) (v : Fin (d * m) → F) (i : Fin d) :
    blockSlice d m v i = fun j ↦ v (finProdFinEquiv (i, j)) :=
  rfl

/-- Pointwise evaluation of `blockSlice`. -/
@[simp, grind =]
theorem blockSlice_apply (d m : ℕ) (v : Fin (d * m) → F) (i : Fin d) (j : Fin m) :
    blockSlice d m v i j = v (finProdFinEquiv (i, j)) :=
  rfl

/-- A vector `e : Fin (d * m) → F` is a `d`-split error of total weight `t` if every block
`e_{[i]}` (`i : Fin d`) has Hamming weight `t / d`. -/
def IsDSplitError [Zero F] [DecidableEq F] (d m : ℕ) (e : Fin (d * m) → F) (t : ℕ) : Prop :=
  ∀ i : Fin d, hammingNorm (blockSlice d m e i) = t / d

/-- Definitional expansion of `IsDSplitError`. -/
theorem isDSplitError_def [Zero F] [DecidableEq F] (d m : ℕ) (e : Fin (d * m) → F) (t : ℕ) :
    IsDSplitError d m e t ↔ ∀ i : Fin d, hammingNorm (blockSlice d m e i) = t / d :=
  Iff.rfl

/-- Unfolding equivalence for `IsDSplitError`. -/
@[simp, grind =]
theorem isDSplitError_iff [Zero F] [DecidableEq F] {d m : ℕ} {e : Fin (d * m) → F} {t : ℕ} :
    IsDSplitError d m e t ↔ ∀ i : Fin d, hammingNorm (blockSlice d m e i) = t / d :=
  Iff.rfl

/-- The Hamming weight of a vector in `Fin (d * m) → F` equals the sum of the Hamming weights of
its `d` blocks. -/
theorem hammingNorm_eq_sum_blockSlice [Zero F] [DecidableEq F]
    (d m : ℕ) (e : Fin (d * m) → F) :
    hammingNorm e = ∑ i : Fin d, hammingNorm (blockSlice d m e i) := by
  simp only [hammingNorm, blockSlice_apply]
  rw [Finset.card_filter,
    ← Equiv.sum_comp finProdFinEquiv (fun k ↦ if e k ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  rfl

/-- When `d ∣ t`, every `d`-split error of parameter `t` has total Hamming weight `t`. -/
theorem IsDSplitError.hammingNorm_eq [Zero F] [DecidableEq F]
    {d m t : ℕ} {e : Fin (d * m) → F} (he : IsDSplitError d m e t) (hdiv : d ∣ t) :
    hammingNorm e = t := by
  rw [hammingNorm_eq_sum_blockSlice]
  have hterm : ∀ i : Fin d, hammingNorm (blockSlice d m e i) = t / d := fun i ↦ he i
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_div_cancel' hdiv]

/-- A vector `e : Fin (d * m) → F` solves the `d`-split syndrome decoding problem
`SD(d, H, s, t)` if `H *ᵥ e = s` and `e` is a `d`-split error of parameter `t`
(Problem 6.2). -/
def IsDSplitSyndromeSolution [Semiring F] [DecidableEq F]
    (d m : ℕ) (H : Matrix ρ (Fin (d * m)) F) (s : ρ → F) (t : ℕ)
    (e : Fin (d * m) → F) : Prop :=
  H *ᵥ e = s ∧ IsDSplitError d m e t

/-- Definitional expansion of `IsDSplitSyndromeSolution`. -/
theorem isDSplitSyndromeSolution_def [Semiring F] [DecidableEq F]
    (d m : ℕ) (H : Matrix ρ (Fin (d * m)) F) (s : ρ → F) (t : ℕ)
    (e : Fin (d * m) → F) :
    IsDSplitSyndromeSolution d m H s t e ↔ H *ᵥ e = s ∧ IsDSplitError d m e t :=
  Iff.rfl

/-- Unfolding equivalence for `IsDSplitSyndromeSolution`. -/
@[simp, grind =]
theorem isDSplitSyndromeSolution_iff [Semiring F] [DecidableEq F]
    {d m : ℕ} {H : Matrix ρ (Fin (d * m)) F} {s : ρ → F} {t : ℕ}
    {e : Fin (d * m) → F} :
    IsDSplitSyndromeSolution d m H s t e ↔ H *ᵥ e = s ∧ IsDSplitError d m e t :=
  Iff.rfl

/-- Every solution to `SD(d, H, s, t)` with `d ∣ t` is also a solution to `SD(1, H, s, t)`. -/
theorem IsDSplitSyndromeSolution.toIsSyndromeSolution [Semiring F] [DecidableEq F]
    {d m t : ℕ} {H : Matrix ρ (Fin (d * m)) F} {s : ρ → F} {e : Fin (d * m) → F}
    (he : IsDSplitSyndromeSolution d m H s t e) (hdiv : d ∣ t) :
    IsSyndromeSolution H s t e :=
  ⟨he.1, he.2.hammingNorm_eq hdiv⟩

/-- The finite set of all `d`-split vectors in `Fin (d * m) → F` of block weight `t / d`. -/
noncomputable def dSplitWeightShell (F : Type*) [Zero F] [DecidableEq F] [Fintype F]
    (d m t : ℕ) : Finset (Fin (d * m) → F) := by
  classical
  exact Finset.univ.filter fun e ↦ IsDSplitError d m e t

/-- Membership in `dSplitWeightShell`. -/
@[simp, grind =]
theorem mem_dSplitWeightShell {F : Type*} [Zero F] [DecidableEq F] [Fintype F]
    {d m t : ℕ} {e : Fin (d * m) → F} :
    e ∈ dSplitWeightShell F d m t ↔ IsDSplitError d m e t := by
  classical
  simp [dSplitWeightShell]

/-- Exact cardinality `\binom{m}{t/d}^d (q - 1)^t` of the `d`-split weight shell when `d ∣ t`
(Eq. (6.4)). -/
theorem card_dSplitWeightShell (F : Type*) [Zero F] [DecidableEq F] [Fintype F]
    {d m t : ℕ} (hdiv : d ∣ t) :
    (dSplitWeightShell F d m t).card =
      (m.choose (t / d)) ^ d * (Fintype.card F - 1) ^ t := by
  let blockEquiv : (Fin (d * m) → F) ≃ (Fin d → Fin m → F) :=
    { toFun := fun e i j ↦ blockSlice d m e i j
      invFun := fun f k ↦ f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun e ↦ by
        ext k
        change e (finProdFinEquiv (finProdFinEquiv.symm k)) = e k
        rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun f ↦ by
        ext i j
        change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
        rw [finProdFinEquiv.symm_apply_apply] }
  have hmap : (dSplitWeightShell F d m t).map blockEquiv.toEmbedding =
      Fintype.piFinset fun _ : Fin d ↦ weightShell (Fin m) F (t / d) := by
    ext f
    simp only [Finset.mem_map, mem_dSplitWeightShell, isDSplitError_iff,
      Equiv.coe_toEmbedding, Fintype.mem_piFinset, mem_weightShell]
    constructor
    · rintro ⟨e, he, rfl⟩ i
      exact he i
    · intro hf
      refine ⟨blockEquiv.symm f, fun i ↦ ?_, blockEquiv.apply_symm_apply f⟩
      have hbi : blockEquiv (blockEquiv.symm f) i = f i :=
        congrFun (blockEquiv.apply_symm_apply f) i
      change hammingNorm (blockEquiv (blockEquiv.symm f) i) = t / d
      rw [hbi]
      exact hf i
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Fintype.card_piFinset] at hcard
  rw [hcard]
  simp only [card_weightShell, Fintype.card_fin, Finset.prod_const, Finset.card_univ, mul_pow,
    ← pow_mul]
  rw [Nat.div_mul_cancel hdiv]

end DSplitDefinition

/-! ### 2. Security Reductions for $d$-Split Decoding (Theorems 6.3 and 6.4) -/

section DSplitReductions

/-- Combinatorial weight ratio `\binom{m}{t/d}^d / \binom{dm}{t}` comparing `d`-split weight-`t`
patterns to arbitrary weight-`t` patterns (Eq. (6.2)). -/
noncomputable def dSplitDensityRatio (d m t : ℕ) : ℝ :=
  (((m.choose (t / d)) ^ d : ℕ) : ℝ) / ((d * m).choose t : ℝ)

/-- Definitional expansion of `dSplitDensityRatio`. -/
theorem dSplitDensityRatio_def (d m t : ℕ) :
    dSplitDensityRatio d m t =
      (((m.choose (t / d)) ^ d : ℕ) : ℝ) / ((d * m).choose t : ℝ) :=
  rfl

private noncomputable def assembleSupportPerm {N : ℕ} (Su Se : Finset (Fin N))
    (p : (↥Su ≃ ↥Se) × (↥(Suᶜ) ≃ ↥(Seᶜ))) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective
    (fun k ↦ if hk : k ∈ Su then (p.1 ⟨k, hk⟩).1 else (p.2 ⟨k, Finset.mem_compl.mpr hk⟩).1)
    (by
      refine ⟨fun k₁ k₂ h ↦ ?_, fun y ↦ ?_⟩
      · dsimp only at h
        by_cases h₁ : k₁ ∈ Su <;> by_cases h₂ : k₂ ∈ Su
        · rw [dite_eq_left h₁, dite_eq_left h₂] at h
          exact congrArg Subtype.val (p.1.injective (Subtype.ext h))
        · rw [dite_eq_left h₁, dite_eq_right h₂] at h
          have hmem1 : (p.1 ⟨k₁, h₁⟩).1 ∈ Se := (p.1 ⟨k₁, h₁⟩).2
          have hmem2 : (p.2 ⟨k₂, Finset.mem_compl.mpr h₂⟩).1 ∉ Se :=
            Finset.mem_compl.mp (p.2 ⟨k₂, Finset.mem_compl.mpr h₂⟩).2
          exact (hmem2 (h ▸ hmem1)).elim
        · rw [dite_eq_right h₁, dite_eq_left h₂] at h
          have hmem1 : (p.2 ⟨k₁, Finset.mem_compl.mpr h₁⟩).1 ∉ Se :=
            Finset.mem_compl.mp (p.2 ⟨k₁, Finset.mem_compl.mpr h₁⟩).2
          have hmem2 : (p.1 ⟨k₂, h₂⟩).1 ∈ Se := (p.1 ⟨k₂, h₂⟩).2
          exact (hmem1 (h.symm ▸ hmem2)).elim
        · rw [dite_eq_right h₁, dite_eq_right h₂] at h
          exact congrArg Subtype.val (p.2.injective (Subtype.ext h))
      · by_cases hy : y ∈ Se
        · refine ⟨(p.1.symm ⟨y, hy⟩).1, ?_⟩
          dsimp only
          rw [dite_eq_left (p.1.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (p.1.apply_symm_apply ⟨y, hy⟩)
        · have hyc : y ∈ Seᶜ := Finset.mem_compl.mpr hy
          refine ⟨(p.2.symm ⟨y, hyc⟩).1, ?_⟩
          dsimp only
          rw [dite_eq_right (Finset.mem_compl.mp (p.2.symm ⟨y, hyc⟩).2)]
          exact congrArg Subtype.val (p.2.apply_symm_apply ⟨y, hyc⟩))

private theorem assembleSupportPerm_apply_of_mem {N : ℕ} {Su Se : Finset (Fin N)}
    (p : (↥Su ≃ ↥Se) × (↥(Suᶜ) ≃ ↥(Seᶜ))) {k : Fin N} (hk : k ∈ Su) :
    assembleSupportPerm Su Se p k = (p.1 ⟨k, hk⟩).1 := by
  simp only [assembleSupportPerm]
  exact dite_eq_left hk

private theorem assembleSupportPerm_apply_of_notMem {N : ℕ} {Su Se : Finset (Fin N)}
    (p : (↥Su ≃ ↥Se) × (↥(Suᶜ) ≃ ↥(Seᶜ))) {k : Fin N} (hk : k ∉ Su) :
    assembleSupportPerm Su Se p k = (p.2 ⟨k, Finset.mem_compl.mpr hk⟩).1 := by
  simp only [assembleSupportPerm]
  exact dite_eq_right hk

/-- Number of coordinate permutations `\sigma \in S_{dm}` mapping a fixed weight-`t` vector `e`
into a `d`-split error pattern (`d ∣ t`), equal to `\binom{m}{t/d}^d \cdot t! \cdot (dm - t)!`. -/
theorem card_perms_isDSplitError_eq {F : Type*} [Zero F] [DecidableEq F]
    {d m t : ℕ} (hdiv : d ∣ t) {e : Fin (d * m) → F} (he : hammingNorm e = t) :
    let _ := Classical.decPred fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t).card =
      (m.choose (t / d)) ^ d * (t.factorial * (d * m - t).factorial) := by
  classical
  dsimp only
  let suppVec : (Fin (d * m) → F) → (Fin (d * m) → ZMod 2) :=
    fun v k ↦ if v k ≠ 0 then 1 else 0
  have hsupp_split : ∀ σ : Equiv.Perm (Fin (d * m)),
      IsDSplitError d m (e ∘ σ) t ↔ suppVec (e ∘ σ) ∈ dSplitWeightShell (ZMod 2) d m t := by
    intro σ
    rw [mem_dSplitWeightShell, isDSplitError_iff, isDSplitError_iff]
    refine forall_congr' fun i ↦ ?_
    have hnorm : hammingNorm (blockSlice d m (suppVec (e ∘ σ)) i) =
        hammingNorm (blockSlice d m (e ∘ σ) i) := by
      have hiff : ∀ j : Fin m,
          ((if e (σ (finProdFinEquiv (i, j))) ≠ 0 then (1 : ZMod 2) else 0) ≠ 0) ↔
            (e (σ (finProdFinEquiv (i, j))) ≠ 0) := by
        intro j
        by_cases hj : e (σ (finProdFinEquiv (i, j))) = 0 <;> simp [hj]
      simp only [hammingNorm, blockSlice_apply, suppVec, Function.comp_apply]
      congr 1
      exact Finset.filter_congr fun j _ ↦ hiff j
    rw [hnorm]
  have hfiber : ∀ u ∈ dSplitWeightShell (ZMod 2) d m t,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ suppVec (e ∘ σ) = u).card =
        t.factorial * (d * m - t).factorial := by
    intro u hu
    have hu_split : IsDSplitError d m u t := mem_dSplitWeightShell.mp hu
    have hu_wt : hammingNorm u = t := hu_split.hammingNorm_eq hdiv
    let Su : Finset (Fin (d * m)) := Finset.univ.filter fun k ↦ u k ≠ 0
    let Se : Finset (Fin (d * m)) := Finset.univ.filter fun k ↦ e k ≠ 0
    have hSu_card : Su.card = t := hu_wt
    have hSe_card : Se.card = t := he
    have hSuc_card : Suᶜ.card = d * m - t := by
      rw [Finset.card_compl, Fintype.card_fin, hSu_card]
    have hSec_card : Seᶜ.card = d * m - t := by
      rw [Finset.card_compl, Fintype.card_fin, hSe_card]
    let eqv : {σ : Equiv.Perm (Fin (d * m)) // suppVec (e ∘ σ) = u} ≃
        (↥Su ≃ ↥Se) × (↥(Suᶜ) ≃ ↥(Seᶜ)) :=
      { toFun := fun σ ↦
          have hmem : ∀ k, k ∈ Su ↔ σ.1 k ∈ Se := by
            intro k
            have hk := congrFun σ.2 k
            simp only [Su, Se, Finset.mem_filter, Finset.mem_univ, true_and, suppVec,
              Function.comp_apply] at hk ⊢
            by_cases hσk : e (σ.1 k) = 0
            · simp only [ne_eq, hσk, not_true_eq_false, ↓reduceIte] at hk
              rw [← hk]
              simp [hσk]
            · simp only [ne_eq, hσk, not_false_eq_true, ↓reduceIte] at hk
              rw [← hk]
              simp [hσk]
          (⟨fun k ↦ ⟨σ.1 k.1, (hmem k.1).mp k.2⟩,
            fun k ↦ ⟨σ.1.symm k.1, (hmem (σ.1.symm k.1)).mpr (by simp [k.2])⟩,
            fun k ↦ Subtype.ext (σ.1.symm_apply_apply k.1),
            fun k ↦ Subtype.ext (σ.1.apply_symm_apply k.1)⟩,
           ⟨fun k ↦ ⟨σ.1 k.1, by
              have hk : k.1 ∉ Su := Finset.mem_compl.mp k.2
              exact Finset.mem_compl.mpr fun h ↦ hk ((hmem k.1).mpr h)⟩,
            fun k ↦ ⟨σ.1.symm k.1, by
              have hk : k.1 ∉ Se := Finset.mem_compl.mp k.2
              refine Finset.mem_compl.mpr fun h ↦ hk ?_
              have h' := (hmem (σ.1.symm k.1)).mp h
              rwa [Equiv.apply_symm_apply] at h'⟩,
            fun k ↦ Subtype.ext (σ.1.symm_apply_apply k.1),
            fun k ↦ Subtype.ext (σ.1.apply_symm_apply k.1)⟩)
        invFun := fun p ↦
          ⟨assembleSupportPerm Su Se p, by
            ext k
            dsimp only [suppVec, Function.comp_apply]
            by_cases hk : k ∈ Su
            · simp only [assembleSupportPerm_apply_of_mem p hk]
              have hSe_k : e (p.1 ⟨k, hk⟩).1 ≠ 0 := (Finset.mem_filter.mp (p.1 ⟨k, hk⟩).2).2
              have hSu_k : u k ≠ 0 := (Finset.mem_filter.mp hk).2
              rw [ite_eq_left hSe_k]
              have h1 : u k = 1 := by
                generalize u k = z at hSu_k ⊢
                fin_cases z
                · exact (hSu_k rfl).elim
                · rfl
              exact h1.symm
            · simp only [assembleSupportPerm_apply_of_notMem p hk]
              have hSec_k : ¬ e (p.2 ⟨k, Finset.mem_compl.mpr hk⟩).1 ≠ 0 := by
                have hmemc := Finset.mem_compl.mp (p.2 ⟨k, Finset.mem_compl.mpr hk⟩).2
                simpa [Se] using hmemc
              have hSu_k : u k = 0 := by
                by_contra hne
                exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
              rw [ite_eq_right hSec_k, hSu_k]⟩
        left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun k ↦ by
          dsimp only
          by_cases hk : k ∈ Su
          · exact assembleSupportPerm_apply_of_mem _ hk
          · exact assembleSupportPerm_apply_of_notMem _ hk)
        right_inv := fun p ↦ Prod.ext
          (Equiv.ext fun k ↦ Subtype.ext (by
            dsimp only
            exact assembleSupportPerm_apply_of_mem p k.2))
          (Equiv.ext fun k ↦ Subtype.ext (by
            dsimp only
            exact assembleSupportPerm_apply_of_notMem p (Finset.mem_compl.mp k.2))) }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_prod]
    have hc1 : Fintype.card (↥Su ≃ ↥Se) = t.factorial := by
      have hsame : Fintype.card ↥Su = Fintype.card ↥Se := by
        simp only [Fintype.card_coe, hSu_card, hSe_card]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hsame), Fintype.card_coe, hSu_card]
    have hc2 : Fintype.card (↥(Suᶜ) ≃ ↥(Seᶜ)) = (d * m - t).factorial := by
      have hsame : Fintype.card ↥(Suᶜ) = Fintype.card ↥(Seᶜ) := by
        simp only [Fintype.card_coe, hSuc_card, hSec_card]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq hsame), Fintype.card_coe, hSuc_card]
    rw [hc1, hc2]
  have hpart_sum :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t).card =
        ∑ u ∈ dSplitWeightShell (ZMod 2) d m t,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ suppVec (e ∘ σ) = u).card := by
    have heq_filter :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t) =
          (dSplitWeightShell (ZMod 2) d m t).biUnion fun u ↦
            Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ suppVec (e ∘ σ) = u := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hsupp_split]
      exact ⟨fun h ↦ ⟨suppVec (e ∘ σ), h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ heq ▸ hu⟩
    rw [heq_filter, Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hpart_sum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    card_dSplitWeightShell (ZMod 2) hdiv, ZMod.card 2]
  simp

/-- **Theorem 6.3 (particular-solution reduction bound).**
For any fixed weight-`t` error `e : Fin (d * m) → F` (`d ∣ t`, `t ≤ d * m`), the fraction of
coordinate permutations `\sigma \in S_{dm}` making `e \circ \sigma` a `d`-split error equals
`\binom{m}{t/d}^d / \binom{dm}{t}`, establishing `\varepsilon_1 = r \cdot \varepsilon_d` (and
hence `\varepsilon_1 \ge r \cdot \varepsilon_d` in Eq. (6.2)). -/
theorem dsplit_particular_reduction_prob {F : Type*} [Zero F] [DecidableEq F]
    {d m t : ℕ} (hdiv : d ∣ t) (ht : t ≤ d * m) {e : Fin (d * m) → F} (he : hammingNorm e = t) :
    let _ := Classical.decPred fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦ IsDSplitError d m (e ∘ σ) t).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (d * m))) : ℝ) = dSplitDensityRatio d m t := by
  classical
  dsimp only
  have hnum := card_perms_isDSplitError_eq hdiv he
  have hden : Fintype.card (Equiv.Perm (Fin (d * m))) =
      (d * m).choose t * (t.factorial * (d * m - t).factorial) := by
    rw [Fintype.card_perm, Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial ht, mul_assoc]
  rw [dSplitDensityRatio_def]
  have hnum_real : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (d * m)) ↦
      IsDSplitError d m (e ∘ σ) t).card : ℝ) =
      (((m.choose (t / d)) ^ d : ℕ) : ℝ) *
        ((t.factorial * (d * m - t).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have hden_real : (Fintype.card (Equiv.Perm (Fin (d * m))) : ℝ) =
      ((d * m).choose t : ℝ) * ((t.factorial * (d * m - t).factorial : ℕ) : ℝ) := by
    exact_mod_cast hden
  have hfac_ne : ((t.factorial * (d * m - t).factorial : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < t.factorial * (d * m - t).factorial :=
      Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos _)
    exact_mod_cast hpos.ne'
  rw [hnum_real, hden_real, mul_div_mul_right _ _ hfac_ne]

/-- Expected number of `d`-split solutions `N_d = 1 + (\binom{n/d}{t/d}^d (q - 1)^t - 1)/q^{n - k}`
when `\mathbf{s} = \mathbf{H} \widetilde{\mathbf{e}}` for an injected `d`-split error
`\widetilde{\mathbf{e}}` (Eq. (6.4)). -/
noncomputable def expectedDSplitSolutions (q d m k t : ℕ) : ℝ :=
  1 + ((((m.choose (t / d)) ^ d * (q - 1) ^ t : ℕ) : ℝ) - 1) / (q : ℝ) ^ (d * m - k)

/-- Definitional expansion of `expectedDSplitSolutions`. -/
theorem expectedDSplitSolutions_def (q d m k t : ℕ) :
    expectedDSplitSolutions q d m k t =
      1 + ((((m.choose (t / d)) ^ d * (q - 1) ^ t : ℕ) : ℝ) - 1) / (q : ℝ) ^ (d * m - k) :=
  rfl

/-- Multi-solution overall success probability `p = 1 - (1 - \varepsilon)^N` when `N` solutions
exist and each particular solution is found with probability `\varepsilon` (Theorem 6.4). -/
noncomputable def multiSolutionSuccessProb (ε N : ℝ) : ℝ :=
  1 - (1 - ε) ^ N

/-- Definitional expansion of `multiSolutionSuccessProb`. -/
theorem multiSolutionSuccessProb_def (ε N : ℝ) :
    multiSolutionSuccessProb ε N = 1 - (1 - ε) ^ N :=
  rfl

/-- **Theorem 6.4 (multiple-solution security lower bound).**
Under `p_d = 1 - (1 - \varepsilon_d)^{N_d}`, `p_1 = 1 - (1 - \varepsilon_1)^{N_1}`, and the
particular-solution reduction `r \cdot \varepsilon_d \le \varepsilon_1 \le r` with
`r = \binom{n/d}{t/d}^d / \binom{n}{t} > 0`, the overall `d`-split success probability satisfies
`p_d \le 1 - (1 - r^{-1} (1 - (1 - p_1)^{1 / N_1}))^{N_d}` (Eq. (6.3)). -/
theorem dsplit_multi_solution_bound {d m t : ℕ} {ε₁ εd p₁ pd N₁ Nd : ℝ}
    (hε11 : ε₁ ≤ 1)
    (hN1 : 0 < N₁) (hNd : 0 ≤ Nd)
    (hr_pos : 0 < dSplitDensityRatio d m t)
    (hpart : dSplitDensityRatio d m t * εd ≤ ε₁)
    (hε1_le_r : ε₁ ≤ dSplitDensityRatio d m t)
    (hpd : pd = multiSolutionSuccessProb εd Nd)
    (hp1 : p₁ = multiSolutionSuccessProb ε₁ N₁) :
    pd ≤ 1 - (1 - (((d * m).choose t : ℝ) / (((m.choose (t / d)) ^ d : ℕ) : ℝ)) *
      (1 - (1 - p₁) ^ (1 / N₁))) ^ Nd := by
  rw [hpd, hp1, multiSolutionSuccessProb_def, multiSolutionSuccessProb_def]
  have h1ε1_nonneg : 0 ≤ 1 - ε₁ := sub_nonneg.mpr hε11
  have h1p1 : 1 - (1 - (1 - ε₁) ^ N₁) = (1 - ε₁) ^ N₁ := by ring
  rw [h1p1, ← Real.rpow_mul h1ε1_nonneg, mul_one_div_cancel hN1.ne', Real.rpow_one]
  have hsub1 : 1 - (1 - ε₁) = ε₁ := by ring
  rw [hsub1]
  have hinv : (((d * m).choose t : ℝ) / (((m.choose (t / d)) ^ d : ℕ) : ℝ)) =
      (dSplitDensityRatio d m t)⁻¹ := by
    rw [dSplitDensityRatio_def, inv_div]
  rw [hinv]
  have hεd_le : εd ≤ (dSplitDensityRatio d m t)⁻¹ * ε₁ := by
    calc εd = (dSplitDensityRatio d m t)⁻¹ * (dSplitDensityRatio d m t * εd) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ ≤ (dSplitDensityRatio d m t)⁻¹ * ε₁ :=
          mul_le_mul_of_nonneg_left hpart (inv_nonneg.mpr hr_pos.le)
  have hbase_le : 1 - (dSplitDensityRatio d m t)⁻¹ * ε₁ ≤ 1 - εd := by linarith
  have hbase_nonneg : 0 ≤ 1 - (dSplitDensityRatio d m t)⁻¹ * ε₁ := by
    have hmul : (dSplitDensityRatio d m t)⁻¹ * ε₁ ≤ 1 := by
      calc (dSplitDensityRatio d m t)⁻¹ * ε₁
          ≤ (dSplitDensityRatio d m t)⁻¹ * dSplitDensityRatio d m t :=
            mul_le_mul_of_nonneg_left hε1_le_r (inv_nonneg.mpr hr_pos.le)
        _ = 1 := inv_mul_cancel₀ hr_pos.ne'
    linarith
  have hrpow : (1 - (dSplitDensityRatio d m t)⁻¹ * ε₁) ^ Nd ≤ (1 - εd) ^ Nd :=
    Real.rpow_le_rpow hbase_nonneg hbase_le hNd
  linarith

end DSplitReductions

/-! ### 3. Formulas for the $2$-Split Projective Stern Algorithm (Appendix A, Eqs. (A.1)–(A.6)) -/

section TwoSplitAppendix

/-- Inner-loop partition probability `q_{\mathrm{in}}` for the `2`-split projective Stern
algorithm (Appendix A, Eq. (A.1)). -/
noncomputable def twoSplitInnerPartProb (n k t p l : ℕ) : ℝ :=
  let a := (k + 1) / 2
  let b := (k + 1) / 4
  let p1 := p / 2
  let r := n - k - 1
  let r1 := r / 2
  let l1 := l / 2
  ((((b.choose p1 * (a - b).choose (p - p1) : ℕ) : ℝ) / (a.choose p : ℝ)) *
    ((((a - b).choose p1 * (k + 1 - 2 * a + b).choose (p - p1) : ℕ) : ℝ) /
      ((k + 1 - a).choose p : ℝ)) *
    ((((r1 - l1).choose (t / 2 - p) * (r - r1 - l + l1).choose (t / 2 - p) : ℕ) : ℝ) /
      ((r1.choose (t / 2 - p) * (r - r1).choose (t / 2 - p) : ℕ) : ℝ)))

/-- Average outer-loop iterations `N_{\mathrm{out}}^{\mathrm{tmp}}` for `2`-split projective Stern
without Canteaut–Chabaud pivot reuse (Appendix A, Eq. (A.2)). -/
noncomputable def twoSplitOuterTemp (n k t p : ℕ) : ℝ :=
  (((n / 2).choose (t / 2) ^ 2 : ℕ) : ℝ) /
    ((((k + 1) / 2).choose p * (k + 1 - (k + 1) / 2).choose p *
        ((n - k - 1) / 2).choose (t / 2 - p) *
        (n - k - 1 - (n - k - 1) / 2).choose (t / 2 - p) : ℕ) : ℝ)

/-- Full Gaussian elimination cost `T_{\mathrm{Gauss}} = (n - k - 1)^2 (n + k + 2)` per outer
iteration in the `2`-split projective Stern algorithm (Appendix A, Eq. (A.3)). -/
def twoSplitGaussCost (n k : ℕ) : ℕ :=
  (n - k - 1) ^ 2 * (n + k + 2)

/-- Exact summation identity `2(n - k - 1) \sum_{i = 1}^{n - k - 1} (n - i + 1) =
(n - k - 1)^2 (n + k + 2)` when `k + 1 ≤ n` (Appendix A, Eq. (A.3)). -/
theorem twoSplitGaussCost_eq_sum {n k : ℕ} (hk : k + 1 ≤ n) :
    2 * (n - k - 1) * ∑ i ∈ Finset.Icc 1 (n - k - 1), (n - i + 1) =
      twoSplitGaussCost n k := by
  rw [twoSplitGaussCost]
  have hsum : ∀ m : ℕ, m ≤ n → 2 * ∑ i ∈ Finset.Icc 1 m, (n - i + 1) = m * (2 * n - m + 1) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.mul_add, ih (by omega)]
      zify [show m ≤ 2 * n by omega, show m + 1 ≤ 2 * n by omega, show m + 1 ≤ n by omega]
      ring
  have hm : n - k - 1 ≤ n := by omega
  calc 2 * (n - k - 1) * ∑ i ∈ Finset.Icc 1 (n - k - 1), (n - i + 1)
      = (n - k - 1) * (2 * ∑ i ∈ Finset.Icc 1 (n - k - 1), (n - i + 1)) := by ring
    _ = (n - k - 1) * ((n - k - 1) * (2 * n - (n - k - 1) + 1)) := by rw [hsum _ hm]
    _ = (n - k - 1) ^ 2 * (n + k + 2) := by
      have hlin : 2 * n - (n - k - 1) + 1 = n + k + 2 := by omega
      rw [hlin]
      ring

/-- Expected number of `2`-split projective solutions
`N_{\mathrm{sol}} = 1 + (\binom{n/2}{t/2}^2 (q - 1)^{t - 1} - 1) / q^{n - k - 1}`
(Appendix A, Eq. (A.4)). -/
noncomputable def twoSplitProjSolutions (q n k t : ℕ) : ℝ :=
  1 + (((((n / 2).choose (t / 2)) ^ 2 * (q - 1) ^ (t - 1) : ℕ) : ℝ) - 1) /
    (q : ℝ) ^ (n - k - 1)

/-- First projective list size `L_1` in the `2`-split projective Stern algorithm
(Appendix A, Eq. (A.5)). -/
noncomputable def twoSplitListSize1 (q k p : ℕ) : ℝ :=
  let a := (k + 1) / 2
  let b := (k + 1) / 4
  let p1 := p / 2
  ((b.choose p1 * (a - b).choose (p - p1) * (q - 1) ^ (p - 1) : ℕ) : ℝ)

/-- Second projective list size `L_2` in the `2`-split projective Stern algorithm
(Appendix A, Eq. (A.6)). -/
noncomputable def twoSplitListSize2 (q k p : ℕ) : ℝ :=
  let a := (k + 1) / 2
  let b := (k + 1) / 4
  let p1 := p / 2
  (((a - b).choose p1 * (k + 1 - 2 * a + b).choose (p - p1) * (q - 1) ^ (p - 1) : ℕ) : ℝ)

end TwoSplitAppendix

/-! ### 4. SDitH Parameter Sets (Section 7, Tables 7.1 & 7.3) -/

section SDitHParameters

/-- Parameter set `(q, n, k, t, d)` with NIST target security level (in bits) for SDitH
(Tables 7.1 & 7.3). -/
@[ext]
structure SDitHParams where
  /-- Field cardinality `q`. -/
  q : ℕ
  /-- Code length `n`. -/
  n : ℕ
  /-- Code dimension `k`. -/
  k : ℕ
  /-- Total error Hamming weight `t`. -/
  t : ℕ
  /-- Number of equal-weight blocks `d`. -/
  d : ℕ
  /-- Target NIST security level in bits. -/
  targetBits : ℕ

/-- The six SDitH v1.0 parameter sets from Table 7.1 (`L1`, `L3`, `L5` over `\mathbb{F}_{256}`
and `\mathbb{F}_{251}`). -/
def sdithV10Params : List SDitHParams :=
  [ ⟨256, 230, 126, 79, 1, 143⟩,
    ⟨251, 230, 126, 79, 1, 143⟩,
    ⟨256, 352, 193, 120, 2, 207⟩,
    ⟨251, 352, 193, 120, 2, 207⟩,
    ⟨256, 480, 278, 150, 2, 272⟩,
    ⟨251, 480, 278, 150, 2, 272⟩ ]

/-- The six updated SDitH v1.1 parameter sets from Table 7.3 (`L1`, `L3`, `L5` over
`\mathbb{F}_{256}` and `\mathbb{F}_{251}`). -/
def sdithV11Params : List SDitHParams :=
  [ ⟨256, 242, 126, 87, 1, 143⟩,
    ⟨251, 242, 126, 87, 1, 143⟩,
    ⟨256, 376, 220, 114, 2, 207⟩,
    ⟨251, 376, 220, 114, 2, 207⟩,
    ⟨256, 494, 282, 156, 2, 272⟩,
    ⟨251, 494, 282, 156, 2, 272⟩ ]

/-- Every SDitH v1.0 and v1.1 parameter tuple satisfies `k < n`, `1 ≤ t ≤ n`, `1 ≤ d`, `d ∣ n`,
and `d ∣ t`. -/
theorem sdith_params_valid :
    ∀ P ∈ sdithV10Params ++ sdithV11Params,
      P.k < P.n ∧ 1 ≤ P.t ∧ P.t ≤ P.n ∧ 1 ≤ P.d ∧ P.d ∣ P.n ∧ P.d ∣ P.t := by
  decide

end SDitHParameters

end Papers.arxiv_2312_02607
