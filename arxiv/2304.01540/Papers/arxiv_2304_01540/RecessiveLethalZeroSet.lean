module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.RecessiveLethalFixed

open scoped NonUnitalAlgEquiv

/-!
# Recessive-Lethal Type `(2, 1)` Algebras: Zero-`x₂` Time Set and Female-Block Symmetry

Formalization of Section 5.2, lines 1366–1482 (, Lemma 1) and the
female-coordinate exchange isomorphism (`main.tex` lines 1636–1638) of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

For any trajectory `z^{(t)} = W^[t](z₀)` on `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂` with non-vanishing
male coordinate `y^{(t)} ≠ 0` for all `t : ℕ`, we define the carrier-extinction time set
`zeroX2Set z₀ = {t : ℕ | x₂^{(t)} = 0}` (`\mathcal{E}_{z^{(0)}}`) and prove the three-way
characterizations of `(zeroX2Set z₀).Infinite` in both `γ₂ = 0` and `γ₂ ≠ 0`, together with the
parameter constraints `γ₁ = 0, δ₂ = 0, 0 < γ₂ < 1, 0 < δ₁ < 1` forced when `γ₂ ≠ 0`, and the
algebra isomorphism `swapFemaleAlgEquiv` exchanging `(x₁, x₂)` and `(γ₁, γ₂, δ₁, δ₂) ↔
(δ₂, δ₁, γ₂, γ₁)`.

## Main declarations

- `Papers.arxiv_2304_01540.zeroX2Set`: carrier-extinction time set
  `{t : ℕ | x2Coord (W^[t] z₀) = 0}`.
- `Papers.arxiv_2304_01540.zeroX2Set_infinite_of_gamma2_eq_zero_tfae`,
  `Papers.arxiv_2304_01540.zeroX2Set_infinite_iff_Ici_subset_of_gamma2_eq_zero`,
  `Papers.arxiv_2304_01540.zeroX2Set_infinite_iff_one_mem_of_gamma2_eq_zero`: Lemma 1(a).
- `Papers.arxiv_2304_01540.params_of_zeroX2Set_infinite_of_gamma2_ne_zero`,
  `Papers.arxiv_2304_01540.zeroX2Set_infinite_of_gamma2_ne_zero_tfae`,
  `Papers.arxiv_2304_01540.zeroX2Set_infinite_iff_even_or_odd_of_gamma2_ne_zero`,
  `Papers.arxiv_2304_01540.zeroX2Set_infinite_iff_init_of_gamma2_ne_zero`: Lemma 1(b).
- `Papers.arxiv_2304_01540.swapFemaleAlgEquiv`: non-unital `ℝ`-algebra equivalence exchanging the
  two female genotypes `XX ↔ XX*`.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Line 1367: `zeroX2Set`, `mem_zeroX2Set_iff`
  - Lemma 1(a) (, lines 1374–1404):
    `zeroX2Set_infinite_of_gamma2_eq_zero_tfae`,
    `zeroX2Set_infinite_iff_Ici_subset_of_gamma2_eq_zero`,
    `zeroX2Set_infinite_iff_one_mem_of_gamma2_eq_zero`
  - Lemma 1(b) (, lines 1380–1482):
    `params_of_zeroX2Set_infinite_of_gamma2_ne_zero`,
    `zeroX2Set_infinite_of_gamma2_ne_zero_tfae`,
    `zeroX2Set_infinite_iff_even_or_odd_of_gamma2_ne_zero`,
    `zeroX2Set_infinite_iff_init_of_gamma2_ne_zero`
  - Lines 1636–1638: `swapFemaleAlgEquiv`

## Formalization Notes

In the proof of Lemma 1(b) (`main.tex` equation `(5.5)`, lines 1418–1427, `arXiv:2304.01540v1`),
starting from `a₁ = γ₁, b₁ = 1, c₁ = γ` at `z^{(t₀ + 1)}`, the iterate `z^{(t₀ + m)}` (`m ≥ 1`) has
the form `(a_m (x₁^{(t₀)} y^{(t₀)})^{2^{m-1}}, γ₂ b_m (x₁^{(t₀)} y^{(t₀)})^{2^{m-1}},
c_m (x₁^{(t₀)} y^{(t₀)})^{2^{m-1}})` without the extra `γ^{2^{m-1}}` prefactor and with index
`t₀ + m` rather than `t₀ + m + 1` (since `c_m` already absorbs `γ` at `m = 1` and squares at each
step). All downstream deductions in Lemma 1(b) hold unchanged using the exact recurrence.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Carrier-extinction time set `zeroX2Set` and the `γ₂ = 0` equivalence -/

section ZeroX2Set

/-- Time set `{t : ℕ | x2Coord (W^[t] z₀) = 0}` where the carrier female coordinate vanishes. -/
def zeroX2Set {γ₁ γ₂ δ₁ δ₂ : ℝ} (z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) : Set ℕ :=
  {t : ℕ | x2Coord ((gonosomalOp (K := ℝ))^[t] z₀) = 0}

theorem zeroX2Set_def {γ₁ γ₂ δ₁ δ₂ : ℝ} (z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    zeroX2Set z₀ = {t : ℕ | x2Coord ((gonosomalOp (K := ℝ))^[t] z₀) = 0} := rfl

@[simp] theorem mem_zeroX2Set_iff {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    {t : ℕ} :
    t ∈ zeroX2Set z₀ ↔ x2Coord ((gonosomalOp (K := ℝ))^[t] z₀) = 0 := Iff.rfl

/-- When `γ₂ = 0`, vanishing of `x₂` at time `t₀` persists for all `t ≥ t₀`. -/
theorem mem_zeroX2Set_of_le_of_gamma2_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0) {t₀ t : ℕ}
    (ht0 : t₀ ∈ zeroX2Set z₀) (hle : t₀ ≤ t) : t ∈ zeroX2Set z₀ := by
  subst hγ2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using ht0
  | succ k ih =>
    simp only [mem_zeroX2Set_iff] at ih ⊢
    rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega, Function.iterate_succ_apply',
      x2Coord_gonosomalOp, ih]
    ring

/-- Forward implication `1 ∈ zeroX2Set z₀ → {t | 1 ≤ t} ⊆ zeroX2Set z₀` when `γ₂ = 0`. -/
theorem Ici_subset_zeroX2Set_of_one_mem {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0) (h1 : 1 ∈ zeroX2Set z₀) :
    {t : ℕ | 1 ≤ t} ⊆ zeroX2Set z₀ :=
  fun _ ht ↦ mem_zeroX2Set_of_le_of_gamma2_eq_zero hγ2 h1 ht

/-- Implication `(zeroX2Set z₀).Infinite → 1 ∈ zeroX2Set z₀` when `γ₂ = 0` and `y^{(t)} ≠ 0`. -/
theorem one_mem_zeroX2Set_of_infinite_of_gamma2_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) : 1 ∈ zeroX2Set z₀ := by
  classical
  subst hγ2
  have hex : ∃ t : ℕ, t ∈ zeroX2Set z₀ := hinf.nonempty
  let t₀ := Nat.find hex
  have ht₀ : t₀ ∈ zeroX2Set z₀ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
  · exact mem_zeroX2Set_of_le_of_gamma2_eq_zero rfl (h0 ▸ ht₀) (Nat.zero_le 1)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hk_not : k ∉ zeroX2Set z₀ := Nat.find_min hex (by omega)
    have hstep : x2Coord ((gonosomalOp (K := ℝ))^[k + 1] z₀) = 0 := by
      simpa [hk] using ht₀
    rw [Function.iterate_succ_apply', x2Coord_gonosomalOp, zero_mul, zero_add] at hstep
    have hδ2 : δ₂ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hstep).resolve_right (hy k))).resolve_right hk_not
    subst hδ2
    simp [mem_zeroX2Set_iff]

/-- Equivalence `(zeroX2Set z₀).Infinite ↔ {t | 1 ≤ t} ⊆ zeroX2Set z₀` when `γ₂ = 0`. -/
theorem zeroX2Set_infinite_iff_Ici_subset_of_gamma2_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    (zeroX2Set z₀).Infinite ↔ {t : ℕ | 1 ≤ t} ⊆ zeroX2Set z₀ :=
  ⟨fun hinf ↦ Ici_subset_zeroX2Set_of_one_mem hγ2
      (one_mem_zeroX2Set_of_infinite_of_gamma2_eq_zero hγ2 hy hinf),
    fun hsub ↦ (Set.Ici_infinite 1).mono hsub⟩

/-- Equivalence `(zeroX2Set z₀).Infinite ↔ 1 ∈ zeroX2Set z₀` when `γ₂ = 0`. -/
theorem zeroX2Set_infinite_iff_one_mem_of_gamma2_eq_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    (zeroX2Set z₀).Infinite ↔ 1 ∈ zeroX2Set z₀ :=
  ⟨one_mem_zeroX2Set_of_infinite_of_gamma2_eq_zero hγ2 hy,
    fun h1 ↦ (Set.Ici_infinite 1).mono (Ici_subset_zeroX2Set_of_one_mem hγ2 h1)⟩

/-- Three-way TFAE characterization of `(zeroX2Set z₀).Infinite` when `γ₂ = 0` and
`∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_infinite_of_gamma2_eq_zero_tfae {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ = 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    List.TFAE
      [(zeroX2Set z₀).Infinite,
        {t : ℕ | 1 ≤ t} ⊆ zeroX2Set z₀,
        1 ∈ zeroX2Set z₀] := by
  tfae_have 1 → 3 := one_mem_zeroX2Set_of_infinite_of_gamma2_eq_zero hγ2 hy
  tfae_have 3 → 2 := Ici_subset_zeroX2Set_of_one_mem hγ2
  tfae_have 2 → 1 := fun hsub ↦ (Set.Ici_infinite 1).mono hsub
  tfae_finish

/-! ### 2. The `γ₂ ≠ 0` recurrence and parity equivalence -/

private def relTriple (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (γ₁, 1, 1 - γ₁ - γ₂)
  | k + 1 =>
    let p := relTriple γ₁ γ₂ δ₁ δ₂ k
    (p.2.2 * (γ₁ * p.1 + δ₁ * γ₂ * p.2.1),
      p.2.2 * (p.1 + δ₂ * p.2.1),
      p.2.2 * ((1 - γ₁ - γ₂) * p.1 + (1 - δ₁ - δ₂) * γ₂ * p.2.1))

private lemma iterate_succ_after_zeroX2 {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} {t₀ : ℕ} (ht₀ : t₀ ∈ zeroX2Set z₀) (k : ℕ) :
    let u := x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀) * yCoord ((gonosomalOp (K := ℝ))^[t₀] z₀)
    let p := relTriple γ₁ γ₂ δ₁ δ₂ k
    (gonosomalOp (K := ℝ))^[t₀ + k + 1] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂
        (p.1 * u ^ (2 ^ k)) (γ₂ * p.2.1 * u ^ (2 ^ k)) (p.2.2 * u ^ (2 ^ k)) := by
  have hx2 : x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀) = 0 := ht₀
  induction k with
  | zero =>
    rw [Nat.add_zero, Function.iterate_succ_apply', eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp, hx2, relTriple,
      pow_zero, pow_one]
    exact ⟨by ring, by ring, by ring⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [show t₀ + (k + 1) + 1 = (t₀ + k + 1) + 1 by omega, Function.iterate_succ_apply', ih,
      eq_recessiveLethalPt_iff]
    simp only [x1Coord_gonosomalOp, x2Coord_gonosomalOp, yCoord_gonosomalOp,
      x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt, relTriple,
      pow_succ, pow_mul]
    exact ⟨by ring, by ring, by ring⟩

private lemma relTriple_nonneg {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (k : ℕ) :
    let p := relTriple γ₁ γ₂ δ₁ δ₂ k
    0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
  obtain ⟨hγ1, hγ2, hδ1, hδ2, hγ, hδ⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  induction k with
  | zero => dsimp only [relTriple]; exact ⟨hγ1, zero_le_one, by linarith⟩
  | succ k ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    dsimp only [relTriple]
    refine ⟨mul_nonneg hc (add_nonneg (mul_nonneg hγ1 ha) (mul_nonneg (mul_nonneg hδ1 hγ2) hb)),
      mul_nonneg hc (add_nonneg ha (mul_nonneg hδ2 hb)),
      mul_nonneg hc (add_nonneg (mul_nonneg (by linarith) ha)
        (mul_nonneg (mul_nonneg (by linarith) hγ2) hb))⟩

private lemma relTriple_fst_pos {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ1 : 0 < γ₁)
    (hc_pos : ∀ k : ℕ, 0 < (relTriple γ₁ γ₂ δ₁ δ₂ k).2.2) (k : ℕ) :
    0 < (relTriple γ₁ γ₂ δ₁ δ₂ k).1 := by
  obtain ⟨_, hγ2, hδ1, _, _, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  induction k with
  | zero => exact hγ1
  | succ k ih =>
    obtain ⟨_, hb, _⟩ := relTriple_nonneg hst k
    dsimp only [relTriple]
    exact mul_pos (hc_pos k)
      (add_pos_of_pos_of_nonneg (mul_pos hγ1 ih) (mul_nonneg (mul_nonneg hδ1 hγ2) hb))

/-- Parameter constraints forced whenever `(zeroX2Set z₀).Infinite` on a stochastic type-`(2, 1)`
recessive-lethal algebra with `γ₂ ≠ 0` and `∀ t, y^{(t)} ≠ 0`: `γ₁ = 0`, `δ₂ = 0`, `0 < γ₂ < 1`,
and `0 < δ₁ < 1`. -/
theorem params_of_zeroX2Set_infinite_of_gamma2_ne_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) :
    γ₁ = 0 ∧ δ₂ = 0 ∧ 0 < γ₂ ∧ γ₂ < 1 ∧ 0 < δ₁ ∧ δ₁ < 1 := by
  obtain ⟨hγ1_nn, hγ2_nn, hδ1_nn, hδ2_nn, hγ_le, hδ_le⟩ :=
    isStochastic_recessiveLethalBasis_iff.mp hst
  have hγ2_pos : 0 < γ₂ := lt_of_le_of_ne hγ2_nn hγ2.symm
  obtain ⟨t₀, ht₀⟩ := hinf.nonempty
  set u := x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀) * yCoord ((gonosomalOp (K := ℝ))^[t₀] z₀)
  have hy_step : ∀ k : ℕ, (relTriple γ₁ γ₂ δ₁ δ₂ k).2.2 * u ^ (2 ^ k) ≠ 0 := fun k ↦ by
    have h := hy (t₀ + k + 1)
    rwa [iterate_succ_after_zeroX2 ht₀ k, yCoord_recessiveLethalPt] at h
  have hu_ne : u ≠ 0 := by simpa [pow_zero] using right_ne_zero_of_mul (hy_step 0)
  have hc_ne : ∀ k : ℕ, (relTriple γ₁ γ₂ δ₁ δ₂ k).2.2 ≠ 0 :=
    fun k ↦ left_ne_zero_of_mul (hy_step k)
  have hc_pos : ∀ k : ℕ, 0 < (relTriple γ₁ γ₂ δ₁ δ₂ k).2.2 :=
    fun k ↦ lt_of_le_of_ne (relTriple_nonneg hst k).2.2 (hc_ne k).symm
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hinf.exists_gt (t₀ + 1)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t₁ = t₀ + (n + 1) + 1 := ⟨t₁ - t₀ - 2, by omega⟩
  have hx2_zero : γ₂ * (relTriple γ₁ γ₂ δ₁ δ₂ (n + 1)).2.1 * u ^ (2 ^ (n + 1)) = 0 := by
    have h := ht₁_mem
    rwa [mem_zeroX2Set_iff, iterate_succ_after_zeroX2 ht₀ (n + 1), x2Coord_recessiveLethalPt] at h
  have hbn1 : (relTriple γ₁ γ₂ δ₁ δ₂ (n + 1)).2.1 = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp hx2_zero).resolve_right
      (pow_ne_zero _ hu_ne))).resolve_left hγ2)
  have hsum_zero : (relTriple γ₁ γ₂ δ₁ δ₂ n).1 + δ₂ * (relTriple γ₁ γ₂ δ₁ δ₂ n).2.1 = 0 :=
    (mul_eq_zero.mp hbn1).resolve_left (hc_ne n)
  obtain ⟨han_nn, hbn_nn, _⟩ := relTriple_nonneg hst n
  have han : (relTriple γ₁ γ₂ δ₁ δ₂ n).1 = 0 := by nlinarith [mul_nonneg hδ2_nn hbn_nn]
  have hδ2_bn : δ₂ * (relTriple γ₁ γ₂ δ₁ δ₂ n).2.1 = 0 := by linarith
  have hγ1_zero : γ₁ = 0 := by
    by_contra hne
    exact (relTriple_fst_pos hst (lt_of_le_of_ne hγ1_nn (Ne.symm hne)) hc_pos n).ne' han
  have hcn1 := hc_ne (n + 1)
  dsimp only [relTriple] at hcn1
  rw [han, mul_zero, zero_add] at hcn1
  have hδ_sub_ne : 1 - δ₁ - δ₂ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
    (right_ne_zero_of_mul hcn1))
  have hbn_ne : (relTriple γ₁ γ₂ δ₁ δ₂ n).2.1 ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hcn1)
  have hδ2_zero : δ₂ = 0 := (mul_eq_zero.mp hδ2_bn).resolve_right hbn_ne
  subst hγ1_zero; subst hδ2_zero
  have hδ1_ne : δ₁ ≠ 0 := by
    intro hδ1_0
    subst hδ1_0
    have hx1_1 : x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := by simp
    have hx1_2 : x1Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
      rw [Function.iterate_succ_apply' _ 1, x1Coord_gonosomalOp]; ring
    have hx2_2 : x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
      rw [Function.iterate_succ_apply' _ 1, x2Coord_gonosomalOp, hx1_1]; ring
    have hy3 : yCoord ((gonosomalOp (K := ℝ))^[3] z₀) = 0 := by
      rw [Function.iterate_succ_apply' _ 2, yCoord_gonosomalOp, hx1_2, hx2_2]; ring
    exact hy 3 hy3
  have hγ_pos : 0 < 1 - 0 - γ₂ := hc_pos 0
  exact ⟨rfl, rfl, hγ2_pos, by linarith,
    lt_of_le_of_ne hδ1_nn hδ1_ne.symm,
    lt_of_le_of_ne (by linarith) fun h1 ↦ hδ_sub_ne (by linarith)⟩

private lemma zeroX2Set_parity_of_off_diag {γ₂ δ₁ : ℝ} {z₀ : RecessiveLethalAlgebra 0 γ₂ δ₁ 0}
    (hγ2 : γ₂ ≠ 0) (hδ1 : δ₁ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    (∀ t : ℕ, t + 2 ∈ zeroX2Set z₀ ↔ t ∈ zeroX2Set z₀) ∧
      ((0 ∈ zeroX2Set z₀ ∧ 1 ∉ zeroX2Set z₀) ∨ (0 ∉ zeroX2Set z₀ ∧ 1 ∈ zeroX2Set z₀) ∨
        (0 ∉ zeroX2Set z₀ ∧ 1 ∉ zeroX2Set z₀)) := by
  have hstep2 : ∀ t : ℕ, t + 2 ∈ zeroX2Set z₀ ↔ t ∈ zeroX2Set z₀ := fun t ↦ by
    have hy1 : yCoord (gonosomalOp (K := ℝ) ((gonosomalOp (K := ℝ))^[t] z₀)) ≠ 0 := by
      simpa [Function.iterate_succ_apply'] using hy (t + 1)
    simp only [mem_zeroX2Set_iff]
    rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_succ_apply', x2Coord_gonosomalOp,
      Function.iterate_succ_apply', x1Coord_gonosomalOp]
    simp only [zero_mul, zero_add, add_zero]
    exact ⟨fun h ↦ (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        hy1)).resolve_left hγ2)).resolve_right (hy t) |>
        (fun h' ↦ (mul_eq_zero.mp h').resolve_left hδ1),
      fun h ↦ by simp [h]⟩
  refine ⟨hstep2, ?_⟩
  by_cases h0 : 0 ∈ zeroX2Set z₀
  · by_cases h1 : 1 ∈ zeroX2Set z₀
    · exfalso
      have hx2_0 : x2Coord z₀ = 0 := h0
      have hx2_1 : x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := h1
      simp only [Function.iterate_one, x2Coord_gonosomalOp, zero_mul, add_zero] at hx2_1
      have hx1_0 : x1Coord z₀ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hx2_1).resolve_right (hy 0))).resolve_left hγ2
      exact hy 1 (by simp [hx1_0, hx2_0])
    · exact Or.inl ⟨h0, h1⟩
  · by_cases h1 : 1 ∈ zeroX2Set z₀
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

private lemma mem_zeroX2Set_iff_even_or_odd_step {S : Set ℕ}
    (hstep : ∀ t : ℕ, t + 2 ∈ S ↔ t ∈ S) (t : ℕ) :
    t ∈ S ↔ (Even t ∧ 0 ∈ S) ∨ (Odd t ∧ 1 ∈ S) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t
    · simp
    · simp [Nat.not_even_one]
    · rw [hstep t, ih t (by omega)]
      have hev : Even (t + 2) ↔ Even t := by simp [Nat.even_add]
      have hodd : Odd (t + 2) ↔ Odd t := by simp [Nat.odd_add]
      rw [hev, hodd]

private lemma even_set_infinite : ({t : ℕ | Even t}).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun _ _ h ↦ by dsimp at h; omega) (fun k ↦ ⟨k, by ring⟩)

private lemma odd_set_infinite : ({t : ℕ | Odd t}).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) (fun k ↦ ⟨k, rfl⟩)

/-- Implication `(zeroX2Set z₀).Infinite → zeroX2Set z₀ = {t | Even t} ∨ zeroX2Set z₀ = {t | Odd t}`
under stochasticity, `γ₂ ≠ 0`, and `∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_eq_even_or_odd_of_gamma2_ne_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinf : (zeroX2Set z₀).Infinite) :
    zeroX2Set z₀ = {t : ℕ | Even t} ∨ zeroX2Set z₀ = {t : ℕ | Odd t} := by
  obtain ⟨hγ1_0, hδ2_0, _, _, hδ1_pos, _⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  subst hγ1_0; subst hδ2_0
  obtain ⟨hstep2, hcases⟩ := zeroX2Set_parity_of_off_diag hγ2 hδ1_pos.ne' hy
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext t; simp [mem_zeroX2Set_iff_even_or_odd_step hstep2 t, h0, h1]
  · right; ext t; simp [mem_zeroX2Set_iff_even_or_odd_step hstep2 t, h0, h1]
  · exfalso
    have hemp : zeroX2Set z₀ = ∅ := by
      ext t; simp [mem_zeroX2Set_iff_even_or_odd_step hstep2 t, h0, h1]
    exact hinf (hemp ▸ Set.finite_empty)

/-- Implication from `zeroX2Set z₀ = {t | Even t} ∨ zeroX2Set z₀ = {t | Odd t}` to the three-step
initial vanishing disjunction under stochasticity, `γ₂ ≠ 0`, and `∀ t, y^{(t)} ≠ 0`. -/
theorem init_of_zeroX2Set_eq_even_or_odd {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hpar : zeroX2Set z₀ = {t : ℕ | Even t} ∨ zeroX2Set z₀ = {t : ℕ | Odd t}) :
    (x1Coord z₀ = 0 ∧ x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧
        x2Coord ((gonosomalOp (K := ℝ))^[3] z₀) = 0) ∨
      (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧ x2Coord z₀ = 0 ∧
        x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0) := by
  have hinf : (zeroX2Set z₀).Infinite :=
    hpar.elim (fun h ↦ h ▸ even_set_infinite) (fun h ↦ h ▸ odd_set_infinite)
  obtain ⟨hγ1_0, hδ2_0, _, _, _, _⟩ :=
    params_of_zeroX2Set_infinite_of_gamma2_ne_zero hst hγ2 hy hinf
  subst hγ1_0; subst hδ2_0
  rcases hpar with hev | hodd
  · right
    have hx2_0 : x2Coord z₀ = 0 := by
      have : (0 : ℕ) ∈ zeroX2Set z₀ := hev ▸ (by decide : Even 0)
      simpa using this
    have hx2_2 : x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
      have : (2 : ℕ) ∈ zeroX2Set z₀ := hev ▸ (by decide : Even 2)
      simpa using this
    exact ⟨by simp [hx2_0], hx2_0, hx2_2⟩
  · left
    have hx2_1 : x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := by
      have : (1 : ℕ) ∈ zeroX2Set z₀ := hodd ▸ (by decide : Odd 1)
      simpa using this
    have hx2_3 : x2Coord ((gonosomalOp (K := ℝ))^[3] z₀) = 0 := by
      have : (3 : ℕ) ∈ zeroX2Set z₀ := hodd ▸ (by decide : Odd 3)
      simpa using this
    have hx1_0 : x1Coord z₀ = 0 := by
      have h := hx2_1
      simp only [Function.iterate_one, x2Coord_gonosomalOp, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hy 0))).resolve_left hγ2
    exact ⟨hx1_0, hx2_1, hx2_3⟩

/-- Implication from the three-step initial vanishing disjunction to
`zeroX2Set z₀ = {t | Even t} ∨ zeroX2Set z₀ = {t | Odd t}` when `γ₂ ≠ 0` and `∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_eq_even_or_odd_of_init {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂} (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hinit : (x1Coord z₀ = 0 ∧ x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧
        x2Coord ((gonosomalOp (K := ℝ))^[3] z₀) = 0) ∨
      (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧ x2Coord z₀ = 0 ∧
        x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0)) :
    zeroX2Set z₀ = {t : ℕ | Even t} ∨ zeroX2Set z₀ = {t : ℕ | Odd t} := by
  rcases hinit with ⟨hx1_0, hx2_1, hx2_3⟩ | ⟨hx1_1, hx2_0, hx2_2⟩
  · right
    have hx2_0_ne : x2Coord z₀ ≠ 0 := fun h ↦ hy 1 (by simp [hx1_0, h])
    have hδ2_0 : δ₂ = 0 := by
      have h := hx2_1
      simp only [Function.iterate_one, x2Coord_gonosomalOp, hx1_0, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hy 0))).resolve_right hx2_0_ne
    subst hδ2_0
    have hδ1_ne : δ₁ ≠ 0 := fun h0 ↦ by
      subst h0
      have hx1_1 : x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := by simp [hx1_0]
      exact hy 2 (by rw [Function.iterate_succ_apply' _ 1, yCoord_gonosomalOp, hx1_1, hx2_1]; ring)
    have hx1_1_ne : x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) ≠ 0 := by
      simp only [Function.iterate_one, x1Coord_gonosomalOp, hx1_0, mul_zero, zero_add]
      exact mul_ne_zero (mul_ne_zero hδ1_ne hx2_0_ne) (hy 0)
    have hγ1_0 : γ₁ = 0 := by
      have h := hx2_3
      rw [Function.iterate_succ_apply' _ 2, x2Coord_gonosomalOp, zero_mul, add_zero,
        Function.iterate_succ_apply' _ 1, x1Coord_gonosomalOp, hx2_1, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (hy 2))).resolve_left hγ2)).resolve_right (hy 1))).resolve_right hx1_1_ne
    subst hγ1_0
    obtain ⟨hstep2, _⟩ := zeroX2Set_parity_of_off_diag hγ2 hδ1_ne hy
    have h0 : 0 ∉ zeroX2Set z₀ := hx2_0_ne
    have h1 : 1 ∈ zeroX2Set z₀ := hx2_1
    ext t; simp [mem_zeroX2Set_iff_even_or_odd_step hstep2 t, h0, h1]
  · left
    have hx1_0_ne : x1Coord z₀ ≠ 0 := fun h ↦ hy 1 (by simp [h, hx2_0])
    have hγ1_0 : γ₁ = 0 := by
      have h := hx1_1
      simp only [Function.iterate_one, x1Coord_gonosomalOp, hx2_0, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hy 0))).resolve_right hx1_0_ne
    subst hγ1_0
    have hx2_1_ne : x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) ≠ 0 := by
      simp only [Function.iterate_one, x2Coord_gonosomalOp, hx2_0, mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero hγ2 hx1_0_ne) (hy 0)
    have hδ2_0 : δ₂ = 0 := by
      have h := hx2_2
      rw [Function.iterate_succ_apply' _ 1, x2Coord_gonosomalOp, hx1_1, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hy 1))).resolve_right hx2_1_ne
    subst hδ2_0
    have hδ1_ne : δ₁ ≠ 0 := fun h0 ↦ by
      subst h0
      have hx1_2 : x1Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
        rw [Function.iterate_succ_apply' _ 1, x1Coord_gonosomalOp, hx1_1]; ring
      exact hy 3 (by rw [Function.iterate_succ_apply' _ 2, yCoord_gonosomalOp, hx1_2, hx2_2]; ring)
    obtain ⟨hstep2, _⟩ := zeroX2Set_parity_of_off_diag hγ2 hδ1_ne hy
    have h0 : 0 ∈ zeroX2Set z₀ := hx2_0
    have h1 : 1 ∉ zeroX2Set z₀ := hx2_1_ne
    ext t; simp [mem_zeroX2Set_iff_even_or_odd_step hstep2 t, h0, h1]

/-- Equivalence `(zeroX2Set z₀).Infinite ↔ zeroX2Set z₀ = {t | Even t} ∨ zeroX2Set z₀ = {t | Odd t}`
under stochasticity, `γ₂ ≠ 0`, and `∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_infinite_iff_even_or_odd_of_gamma2_ne_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    (zeroX2Set z₀).Infinite ↔
      zeroX2Set z₀ = {t : ℕ | Even t} ∨ zeroX2Set z₀ = {t : ℕ | Odd t} :=
  ⟨zeroX2Set_eq_even_or_odd_of_gamma2_ne_zero hst hγ2 hy,
    fun h ↦ h.elim (fun hev ↦ hev ▸ even_set_infinite) (fun hodd ↦ hodd ▸ odd_set_infinite)⟩

/-- Equivalence between `(zeroX2Set z₀).Infinite` and the three-step initial vanishing disjunction
under stochasticity, `γ₂ ≠ 0`, and `∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_infinite_iff_init_of_gamma2_ne_zero {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    (zeroX2Set z₀).Infinite ↔
      (x1Coord z₀ = 0 ∧ x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧
          x2Coord ((gonosomalOp (K := ℝ))^[3] z₀) = 0) ∨
        (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧ x2Coord z₀ = 0 ∧
          x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0) :=
  ⟨fun hinf ↦ init_of_zeroX2Set_eq_even_or_odd hst hγ2 hy
      (zeroX2Set_eq_even_or_odd_of_gamma2_ne_zero hst hγ2 hy hinf),
    fun hinit ↦ (zeroX2Set_infinite_iff_even_or_odd_of_gamma2_ne_zero hst hγ2 hy).mpr
      (zeroX2Set_eq_even_or_odd_of_init hγ2 hy hinit)⟩

/-- Three-way TFAE characterization of `(zeroX2Set z₀).Infinite` when `γ₂ ≠ 0` on a stochastic
recessive-lethal algebra with `∀ t, y^{(t)} ≠ 0`. -/
theorem zeroX2Set_infinite_of_gamma2_ne_zero_tfae {γ₁ γ₂ δ₁ δ₂ : ℝ}
    {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hγ2 : γ₂ ≠ 0)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) :
    List.TFAE
      [(zeroX2Set z₀).Infinite,
        zeroX2Set z₀ = {t : ℕ | Even t} ∨ zeroX2Set z₀ = {t : ℕ | Odd t},
        (x1Coord z₀ = 0 ∧ x2Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧
            x2Coord ((gonosomalOp (K := ℝ))^[3] z₀) = 0) ∨
          (x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 ∧ x2Coord z₀ = 0 ∧
            x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0)] := by
  tfae_have 1 → 2 := zeroX2Set_eq_even_or_odd_of_gamma2_ne_zero hst hγ2 hy
  tfae_have 2 → 3 := init_of_zeroX2Set_eq_even_or_odd hst hγ2 hy
  tfae_have 3 → 2 := zeroX2Set_eq_even_or_odd_of_init hγ2 hy
  tfae_have 2 → 1 := fun h ↦
    h.elim (fun hev ↦ hev ▸ even_set_infinite) (fun hodd ↦ hodd ▸ odd_set_infinite)
  tfae_finish

end ZeroX2Set

/-! ### 3. Female-block exchange isomorphism `swapFemaleAlgEquiv` -/

section SwapFemale

private lemma mul_eq_gonosomalOp_polar {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (u v : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    u * v = gonosomalOp (K := ℝ) (u + v) - gonosomalOp (K := ℝ) u - gonosomalOp (K := ℝ) v := by
  have hcomm := (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).comm v u
  rw [gonosomalOp_def, gonosomalOp_def, gonosomalOp_def, add_mul, mul_add, mul_add, hcomm,
    ← smul_sub, ← smul_sub]
  have hsub : u * u + u * v + (u * v + v * v) - u * u - v * v = (2 : ℝ) • (u * v) := by
    rw [two_smul]; abel
  rw [hsub, smul_smul]; norm_num

/-- Non-unital `ℝ`-algebra isomorphism exchanging the two female genotypes `(x₁, x₂) ↦ (x₂, x₁)` and
re-indexing parameters `(γ₁, γ₂, δ₁, δ₂) ↦ (δ₂, δ₁, γ₂, γ₁)`. -/
def swapFemaleAlgEquiv (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂ ≃ₙₐ[ℝ] RecessiveLethalAlgebra δ₂ δ₁ γ₂ γ₁ where
  toFun z := recessiveLethalPt δ₂ δ₁ γ₂ γ₁ (x2Coord z) (x1Coord z) (yCoord z)
  invFun w := recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (x2Coord w) (x1Coord w) (yCoord w)
  left_inv z := RecessiveLethalAlgebra.ext_coords rfl rfl rfl
  right_inv w := RecessiveLethalAlgebra.ext_coords rfl rfl rfl
  map_add' u v := RecessiveLethalAlgebra.ext_coords rfl rfl rfl
  map_smul' c u := RecessiveLethalAlgebra.ext_coords rfl rfl rfl
  map_mul' u v := by
    rw [mul_eq_gonosomalOp_polar, mul_eq_gonosomalOp_polar]
    refine RecessiveLethalAlgebra.ext_coords ?_ ?_ ?_ <;>
      simp [sub_eq_add_neg] <;> ring

section SwapFemaleSimp
variable (γ₁ γ₂ δ₁ δ₂ : ℝ) (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂)

@[simp] theorem x1Coord_swapFemaleAlgEquiv :
    x1Coord (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) = x2Coord z := rfl
@[simp] theorem x2Coord_swapFemaleAlgEquiv :
    x2Coord (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) = x1Coord z := rfl
@[simp] theorem yCoord_swapFemaleAlgEquiv :
    yCoord (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) = yCoord z := rfl

theorem swapFemaleAlgEquiv_symm :
    (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂).symm = swapFemaleAlgEquiv δ₂ δ₁ γ₂ γ₁ := rfl

theorem swapFemaleAlgEquiv_recessiveLethalPt (x₁ x₂ y : ℝ) :
    swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) =
      recessiveLethalPt δ₂ δ₁ γ₂ γ₁ x₂ x₁ y := rfl

theorem weight_swapFemaleAlgEquiv :
    (recessiveLethalBasis δ₂ δ₁ γ₂ γ₁).weight (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) =
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).weight z := by simp; ring

theorem l1Norm_swapFemaleAlgEquiv :
    (recessiveLethalBasis δ₂ δ₁ γ₂ γ₁).l1Norm (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) =
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm z := by simp; ring

theorem iterate_normalizedOp_swapFemaleAlgEquiv (t : ℕ) :
    (recessiveLethalBasis δ₂ δ₁ γ₂ γ₁).normalizedOp^[t] (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ z) =
      swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂ ((recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z) := by
  have hconj := congrFun (algEquiv_conj_normalizedOp (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂)
    (recessiveLethalBasis δ₂ δ₁ γ₂ γ₁) (swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂)
    (weight_swapFemaleAlgEquiv γ₁ γ₂ δ₁ δ₂)).2.2
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
    simp

end SwapFemaleSimp

end SwapFemale

end Papers.arxiv_2304_01540

end
