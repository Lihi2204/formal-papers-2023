module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.PowerCharpoly
public import Papers.arxiv_2302_10496.PseudoCharFun

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2302_10496.CoveringWalks
import Papers.arxiv_2302_10496.PowerEigenvalues

/-!
# Multiplicity of the Spectral Radius (Section 7: Lemma 7.1, Theorem 7.2, Proposition 7.3)

This module formalizes Section 7 of `arXiv:2302.10496` (v1):

1. **Proposition 7.3**: `avgSignedMult_adjSpectralRadius_eq` and
   `exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq`,
   showing that the average multiplicity of `ρ(G)` across all signed graphs on a connected graph `G`
   equals `2 ^ (-|E| + |V| - 1)` and coincides with its multiplicity in `β(λ)`.
2. **Asymptotic parity-closed walk limit**:
   `tendsto_parityClosedWalkCount_div_pow_adjSpectralRadius`, proving
   `lim_{ℓ → ∞} P_{2ℓ}(G) / ρ(G)^{2ℓ} = 2 ^ (|V| - |E|)`.
3. **Lemma 7.1**: `spectralRadiusTotalMult` ($n_\rho(G^{(k)})$) and
   `tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult`, proving
   `n_ρ(G^{(k)}) = 2^(|E| - |V|) * k^(|E|(k - 3) + |V|) * lim_{ℓ → ∞} (P_{2ℓ}(G) / ρ(G)^{2ℓ})`.
4. **Theorem 7.2**: `spectralRadiusTotalMult_eq` and
   `algMultiplicity_powerSpectralRadius_eq`, proving that the algebraic multiplicity of
   `ρ(G^{(k)})` in `φ_{G^{(k)}}(λ)` is `k ^ (|E|(k - 3) + |V| - 1)` for every connected finite
   graph `G` and `k ≥ 3`.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including Lemma 7.1 and Theorem 7.2 via `Hypermatrix.exists_hypermatrixDetPoly`
and `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum` (both proved in
`PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped BigOperators Finset Matrix Polynomial

/-! ### 1. Finite-Sum Limit Helper and Positivity of `G.adjSpectralRadius` -/

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For any connected graph `G` on a nontrivial finite vertex type, `0 < G.adjSpectralRadius`. -/
theorem adjSpectralRadius_pos_of_connected_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.adjSpectralRadius := by
  have hpos3 : 0 < (powerSpectralRadius G 3) ^ 3 :=
    pow_pos (powerSpectralRadius_pos_of_connected_nontrivial hG (by omega)) 3
  rw [powerSpectralRadius_pow_eq_adjSpectralRadius_sq hG (by omega)] at hpos3
  have hne : G.adjSpectralRadius ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hpos3
    exact lt_irrefl 0 hpos3
  exact lt_of_le_of_ne G.adjSpectralRadius_nonneg hne.symm

/-! ### 2. Proposition 7.3 and Asymptotics of `P_{2ℓ}(G) / ρ(G)^{2ℓ}` -/

/-- Proposition 7.3 (part 1): on any connected finite graph `G`, the
average root multiplicity of `G.adjSpectralRadius` across all `2 ^ |E|` signed graphs on `G` equals
`2 ^ (-|E| + |V| - 1)`. -/
theorem avgSignedMult_adjSpectralRadius_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ((∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity G.adjSpectralRadius : ℕ) : ℝ) /
        (2 : ℝ) ^ #G.edgeFinset =
      (2 : ℝ) ^ (-(#G.edgeFinset : ℤ) + (Fintype.card V : ℤ) - 1) := by
  classical
  have : Nonempty V := hG.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hsum : (∑ π : EdgeSign G, (signedCharpoly ℝ G π).rootMultiplicity G.adjSpectralRadius) =
      2 ^ (Fintype.card V - 1) := by
    simp_rw [rootMultiplicity_signedCharpoly_adjSpectralRadius hG]
    rw [← Finset.card_filter, ← Fintype.card_subtype, card_balancedSign_of_connected hG]
  rw [hsum, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (Fintype.card V - 1),
    ← zpow_natCast (2 : ℝ) #G.edgeFinset, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- Proposition 7.3 (part 2): for any connected graph `G` on a nontrivial
finite vertex set, `G.adjSpectralRadius ^ 2` occurs at a unique index `i₀ : EigSqIdx G`, and its
multiplicity `pseudoMult G i₀` in `β(λ)` equals `2 ^ (-|E| + |V| - 1)`. -/
theorem exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃! i₀ : EigSqIdx G,
      eigSqVal G i₀ = G.adjSpectralRadius ^ 2 ∧
        pseudoMult G i₀ = (2 : ℝ) ^ (-(#G.edgeFinset : ℤ) + (Fintype.card V : ℤ) - 1) := by
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_connected_nontrivial hG
  have : Nonempty V := hG.nonempty
  let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hj₀_eq : signedAdjEigenvalues G (posSign G) j₀ = G.adjSpectralRadius := by
    rw [signedAdjEigenvalues_posSign, SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero]
  have hmem : G.adjSpectralRadius ^ 2 ∈ signedSubgraphSqEigenvalues G := by
    rw [← hj₀_eq]
    exact signedAdjEigenvalues_sq_mem_signedSubgraphSqEigenvalues G (posSign G) j₀
      (hj₀_eq ▸ hρ_pos.ne')
  have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
    rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
  have hmem_range : G.adjSpectralRadius ^ 2 ∈ Set.range (eigSqVal G) := by
    rw [hrange]; exact Finset.mem_coe.mpr hmem
  obtain ⟨i₀, hi₀⟩ := hmem_range
  have hsqrt : Real.sqrt (eigSqVal G i₀) = G.adjSpectralRadius := by
    rw [hi₀, Real.sqrt_sq hρ_pos.le]
  have hpm : pseudoMult G i₀ = (2 : ℝ) ^ (-(#G.edgeFinset : ℤ) + (Fintype.card V : ℤ) - 1) := by
    rw [congrFun (pseudoMult_eq_avgSignedEigMultiplicity G) i₀, avgSignedEigMultiplicity_def,
      totalSignedEigMultiplicity_def, hsqrt, avgSignedMult_adjSpectralRadius_eq hG]
  exact ⟨i₀, ⟨hi₀, hpm⟩, fun i hi ↦ eigSqVal_injective G (hi.1.trans hi₀.symm)⟩

/-- Asymptotic growth of parity-closed walks on a nontrivial connected graph:
`lim_{ℓ → ∞} P_{2ℓ}(G) / ρ(G)^{2ℓ} = 2 ^ (|V| - |E|)`. -/
theorem tendsto_parityClosedWalkCount_div_pow_adjSpectralRadius {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ (parityClosedWalkCount G (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ))
      Filter.atTop (nhds ((2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ)))) := by
  classical
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_connected_nontrivial hG
  have hρ_sq_pos : 0 < G.adjSpectralRadius ^ 2 := sq_pos_of_pos hρ_pos
  obtain ⟨i₀, ⟨hi₀_val, hi₀_mult⟩, _⟩ :=
    exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq hG
  let f : EigSqIdx G → ℕ → ℝ := fun i ℓ ↦
    2 * pseudoMult G i * (eigSqVal G i / G.adjSpectralRadius ^ 2) ^ ℓ
  let g : EigSqIdx G → ℝ := fun i ↦ if i = i₀ then 2 * pseudoMult G i₀ else 0
  have hev : (fun ℓ : ℕ ↦ (parityClosedWalkCount G (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ))
      =ᶠ[Filter.atTop] (fun ℓ : ℕ ↦ ∑ i : EigSqIdx G, f i ℓ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩
    dsimp only
    rw [parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even G hℓ,
      show G.adjSpectralRadius ^ (2 * ℓ) = (G.adjSpectralRadius ^ 2) ^ ℓ by rw [pow_mul],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    rw [div_pow]
    ring
  have hsum_g : (∑ i : EigSqIdx G, g i) =
      (2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ)) := by
    dsimp only [g]
    rw [Finset.sum_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, ↓reduceIte, hi₀_mult]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(#G.edgeFinset : ℤ) + (Fintype.card V : ℤ) - 1) =
        (2 : ℝ) ^ (-(#G.edgeFinset : ℤ) + (Fintype.card V : ℤ) - 1 + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    rw [h2]
    congr 1
    ring
  rw [← hsum_g]
  refine (tendsto_sum_finset Finset.univ f g fun i _ ↦ ?_).congr' hev.symm
  by_cases hi : i = i₀
  · subst hi
    simp only [f, g, hi₀_val, div_self hρ_sq_pos.ne', one_pow, mul_one, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [f, g, hi, ↓reduceIte]
    have hlt_sq : eigSqVal G i < G.adjSpectralRadius ^ 2 :=
      lt_of_le_of_ne (eigSqVal_le_adjSpectralRadius_sq G i)
        (fun heq ↦ hi (eigSqVal_injective G (heq.trans hi₀_val.symm)))
    have hratio_nn : 0 ≤ eigSqVal G i / G.adjSpectralRadius ^ 2 :=
      div_nonneg (eigSqVal_pos G i).le hρ_sq_pos.le
    have hratio_lt : eigSqVal G i / G.adjSpectralRadius ^ 2 < 1 :=
      (div_lt_one hρ_sq_pos).mpr hlt_sq
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)

/-! ### 3. Total Multiplicity `n_ρ(G^{(k)})`, Lemma 7.1, and Theorem 7.2 -/

/-- Total multiplicity `n_ρ(G^{(k)})` (`sp21feb.tex`, p. 16) of all eigenvalues `μ ∈ ℂ` of `G^{(k)}`
satisfying `‖μ‖ = powerSpectralRadius G k`, counted with algebraic multiplicity in
`powerCharpoly G k`. -/
noncomputable def spectralRadiusTotalMult {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ℕ := by
  classical
  exact ((powerCharpoly G k).roots.filter fun μ : ℂ ↦ ‖μ‖ = powerSpectralRadius G k).card

/-- Unapplied definition of `spectralRadiusTotalMult`. -/
theorem spectralRadiusTotalMult_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    spectralRadiusTotalMult G k = by
      classical
      exact ((powerCharpoly G k).roots.filter
        fun μ : ℂ ↦ ‖μ‖ = powerSpectralRadius G k).card := by
  rfl

/-- `spectralRadiusTotalMult G k` equals the sum of `(powerCharpoly G k).rootMultiplicity μ` over
all distinct roots `μ` with `‖μ‖ = powerSpectralRadius G k`. -/
theorem spectralRadiusTotalMult_eq_sum_rootMultiplicity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    spectralRadiusTotalMult G k = by
      classical
      exact ∑ μ ∈ (powerCharpoly G k).roots.toFinset with ‖μ‖ = powerSpectralRadius G k,
        (powerCharpoly G k).rootMultiplicity μ := by
  classical
  rw [spectralRadiusTotalMult_def]
  set R := (powerCharpoly G k).roots
  set P : ℂ → Prop := fun μ ↦ ‖μ‖ = powerSpectralRadius G k
  have hbind : R.filter P =
      (R.toFinset.filter P).val.bind fun μ ↦ Multiset.replicate (R.count μ) μ := by
    ext μ
    rw [Multiset.count_filter, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
    by_cases hP : P μ
    · simp only [hP, ↓reduceIte]
      by_cases hmem : μ ∈ R.toFinset
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hne; simp [Multiset.count_replicate, hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, hP⟩) h
      · rw [Finset.sum_eq_zero]
        · exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hmem)
        · intro ν hν
          have hne : ν ≠ μ := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp hν).1)
          simp [Multiset.count_replicate, hne]
    · simp only [hP, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hne : ν ≠ μ := fun h ↦ hP (h ▸ (Finset.mem_filter.mp hν).2)
      simp [Multiset.count_replicate, hne]
  rw [hbind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Multiset.card_replicate, Polynomial.count_roots]

/-- For connected `G` on a nontrivial finite vertex type and `3 ≤ k`,
`spectralRadiusTotalMult G k` equals both `k * orbitMultiplicity (ρ(G)^2)` and
`k * algMultiplicity (ρ(G^{(k)}))`. -/
theorem spectralRadiusTotalMult_eq_mul_algMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (hk : 3 ≤ k) :
    (∀ i₀ : EigSqIdx G, eigSqVal G i₀ = G.adjSpectralRadius ^ 2 →
      spectralRadiusTotalMult G k = by
        classical
        exact k * (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i₀ : ℂ)) ∧
    (spectralRadiusTotalMult G k = by
      classical
      exact k * (powerAdjTensorC G k).algMultiplicity (powerSpectralRadius G k : ℂ)) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  have hρ_pos : 0 < powerSpectralRadius G k :=
    powerSpectralRadius_pos_of_connected_nontrivial hG hk
  have hρ_pow : (powerSpectralRadius G k) ^ k = G.adjSpectralRadius ^ 2 :=
    powerSpectralRadius_pow_eq_adjSpectralRadius_sq hG hk
  obtain ⟨i₀, ⟨hi₀_val, _⟩, _⟩ := exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq hG
  have horb_eq : spectralRadiusTotalMult G k =
      k * (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i₀ : ℂ) := by
    rw [spectralRadiusTotalMult_def, powerCharpoly_eq_pow_mul_prod_orbitMultiplicity G hk]
    set m₀ := (powerAdjTensorC G k).algMultiplicity 0
    set m := fun i : EigSqIdx G ↦ (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ)
    have hX_ne : (Polynomial.X ^ m₀ : ℂ[X]) ≠ 0 := (Polynomial.monic_X_pow m₀).ne_zero
    have hfac_ne : ∀ i : EigSqIdx G,
        ((Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)) ^ (m i)) ≠ 0 := fun i ↦
      ((Polynomial.monic_X_pow_sub_C (eigSqVal G i : ℂ) (by omega)).pow _).ne_zero
    have hprod_ne : (∏ i : EigSqIdx G,
        (Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)) ^ (m i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i
    rw [Polynomial.roots_mul (mul_ne_zero hX_ne hprod_ne), Multiset.filter_add, Multiset.card_add]
    have hzero_part : (((Polynomial.X ^ m₀ : ℂ[X]).roots).filter
        fun μ : ℂ ↦ ‖μ‖ = powerSpectralRadius G k).card = 0 := by
      rw [Polynomial.roots_X_pow]
      simp [hρ_pos.ne]
    rw [hzero_part, zero_add,
      Polynomial.roots_prod _ Finset.univ hprod_ne,
      Multiset.filter_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_eq_single i₀]
    · dsimp only [Function.comp_apply]
      set q : ℂ[X] := Polynomial.X ^ k - Polynomial.C (eigSqVal G i₀ : ℂ)
      have hq_mon : q.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
      rw [Polynomial.roots_pow, Multiset.filter_nsmul, Multiset.card_nsmul]
      have hall : q.roots.filter (fun μ : ℂ ↦ ‖μ‖ = powerSpectralRadius G k) = q.roots := by
        rw [Multiset.filter_eq_self]
        intro μ hμ
        have hroot : q.IsRoot μ := (Polynomial.mem_roots hq_mon.ne_zero).mp hμ
        rw [Polynomial.IsRoot.def] at hroot
        simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        have hnorm_pow : ‖μ‖ ^ k = (powerSpectralRadius G k) ^ k := by
          rw [← norm_pow, hroot, Complex.norm_real, Real.norm_of_nonneg (eigSqVal_pos G i₀).le,
            hi₀_val, hρ_pow]
        exact pow_left_inj₀ (norm_nonneg μ) hρ_pos.le (by omega : k ≠ 0) |>.mp hnorm_pow
      rw [hall, ← (IsAlgClosed.splits q).natDegree_eq_card_roots,
        Polynomial.natDegree_X_pow_sub_C, mul_comm]
    · intro i _ hne
      dsimp only [Function.comp_apply]
      set q : ℂ[X] := Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)
      have hq_mon : q.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
      rw [Polynomial.roots_pow, Multiset.filter_nsmul, Multiset.card_nsmul]
      have hemp : q.roots.filter (fun μ : ℂ ↦ ‖μ‖ = powerSpectralRadius G k) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro μ hμ hnorm
        have hroot : q.IsRoot μ := (Polynomial.mem_roots hq_mon.ne_zero).mp hμ
        rw [Polynomial.IsRoot.def] at hroot
        simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        have heq_val : eigSqVal G i = eigSqVal G i₀ := by
          calc
            eigSqVal G i = ‖(eigSqVal G i : ℂ)‖ :=
              (Real.norm_of_nonneg (eigSqVal_pos G i).le).symm.trans (Complex.norm_real _).symm
            _ = ‖μ‖ ^ k := by rw [← hroot, norm_pow]
            _ = eigSqVal G i₀ := by rw [hnorm, hρ_pow, hi₀_val]
        exact hne (eigSqVal_injective G heq_val)
      simp [hemp]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hii : i = i₀ := eigSqVal_injective G (hi.trans hi₀_val.symm)
    subst hii; exact horb_eq
  · rw [horb_eq]
    congr 1
    symm
    refine algMultiplicity_powerAdjTensorC_eq_orbitMultiplicity G hk ?_
    exact_mod_cast (hρ_pow.trans hi₀_val.symm)

/-- Asymptotic growth of `powerMomentFormula G k (ℓ * k) / ρ(G)^{2ℓ}`:
`lim_{ℓ → ∞} S_{ℓk}(G^{(k)}) / ρ(G)^{2ℓ} = n_ρ(G^{(k)})`. -/
theorem tendsto_powerMomentFormula_div_pow_adjSpectralRadius {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ powerMomentFormula G k (ℓ * k) / G.adjSpectralRadius ^ (2 * ℓ))
      Filter.atTop (nhds (spectralRadiusTotalMult G k : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_connected_nontrivial hG
  have hρ_sq_pos : 0 < G.adjSpectralRadius ^ 2 := sq_pos_of_pos hρ_pos
  obtain ⟨i₀, ⟨hi₀_val, _⟩, _⟩ := exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq hG
  have hnρ := (spectralRadiusTotalMult_eq_mul_algMultiplicity hG hk).1 i₀ hi₀_val
  set m := fun i : EigSqIdx G ↦ (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ)
  let f : EigSqIdx G → ℕ → ℝ := fun i ℓ ↦
    (k : ℝ) * (m i : ℝ) * (eigSqVal G i / G.adjSpectralRadius ^ 2) ^ ℓ
  let g : EigSqIdx G → ℝ := fun i ↦ if i = i₀ then (k : ℝ) * (m i₀ : ℝ) else 0
  have hev : (fun ℓ : ℕ ↦ powerMomentFormula G k (ℓ * k) / G.adjSpectralRadius ^ (2 * ℓ))
      =ᶠ[Filter.atTop] (fun ℓ : ℕ ↦ ∑ i : EigSqIdx G, f i ℓ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩
    have hmomC : (powerMomentFormula G k (ℓ * k) : ℂ) =
        ∑ i : EigSqIdx G, (k : ℂ) * (m i : ℂ) * (eigSqVal G i : ℂ) ^ ℓ := by
      rw [← powerSpectralMoment_eq_powerMomentFormula G hk (Nat.mul_pos hℓ (by omega)),
        powerSpectralMoment_eq_spectralMoment,
        Hypermatrix.spectralMoment_mul_eq_sum_orbitMultiplicity (by omega : 2 ≤ k)
          (powerAdjTensorC G k)
          (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd)
          (S := (signedSubgraphSqEigenvalues G).map ⟨Complex.ofReal, Complex.ofReal_injective⟩)
          (by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ⟨s, hs, hs0⟩
            exact zero_notMem_signedSubgraphSqEigenvalues G
              (Complex.ofReal_injective (hs0.trans Complex.ofReal_zero.symm) ▸ hs))
          (fun _ hμ0 hμ ↦ by
            obtain ⟨s, hs, hp⟩ := pow_mem_signedSubgraphSqEigenvalues_of_isEigenvalue G hk hμ0 hμ
            exact Finset.mem_map.mpr ⟨s, hs, hp.symm⟩) hℓ,
        Finset.sum_map]
      symm
      refine Finset.sum_bij (fun i _ ↦ eigSqVal G i)
        (fun i _ ↦ eigSqVal_mem G i)
        (fun _ _ _ _ h ↦ eigSqVal_injective G h)
        (fun s hs ↦ by
          have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
            rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
          have hs' : s ∈ Set.range (eigSqVal G) := by
            rw [hrange]; exact Finset.mem_coe.mpr hs
          obtain ⟨i, hi⟩ := hs'
          exact ⟨i, Finset.mem_univ i, hi⟩)
        (fun _ _ ↦ rfl)
    have hmomR : powerMomentFormula G k (ℓ * k) =
        ∑ i : EigSqIdx G, (k : ℝ) * (m i : ℝ) * (eigSqVal G i) ^ ℓ := by
      exact_mod_cast hmomC
    dsimp only
    rw [hmomR, show G.adjSpectralRadius ^ (2 * ℓ) = (G.adjSpectralRadius ^ 2) ^ ℓ by rw [pow_mul],
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    rw [div_pow]
    ring
  have hsum_g : (∑ i : EigSqIdx G, g i) = (spectralRadiusTotalMult G k : ℝ) := by
    dsimp only [g]
    rw [Finset.sum_ite_eq' Finset.univ i₀]
    simp only [Finset.mem_univ, ↓reduceIte, hnρ, Nat.cast_mul]
    rfl
  rw [← hsum_g]
  refine (tendsto_sum_finset Finset.univ f g fun i _ ↦ ?_).congr' hev.symm
  by_cases hi : i = i₀
  · subst hi
    simp only [f, g, hi₀_val, div_self hρ_sq_pos.ne', one_pow, mul_one, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [f, g, hi, ↓reduceIte]
    have hlt_sq : eigSqVal G i < G.adjSpectralRadius ^ 2 :=
      lt_of_le_of_ne (eigSqVal_le_adjSpectralRadius_sq G i)
        (fun heq ↦ hi (eigSqVal_injective G (heq.trans hi₀_val.symm)))
    have hratio_nn : 0 ≤ eigSqVal G i / G.adjSpectralRadius ^ 2 :=
      div_nonneg (eigSqVal_pos G i).le hρ_sq_pos.le
    have hratio_lt : eigSqVal G i / G.adjSpectralRadius ^ 2 < 1 :=
      (div_lt_one hρ_sq_pos).mpr hlt_sq
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)

/-- Upper bound `p_{2ℓ}(H) ≤ P_{2ℓ}(H) ≤ |V(H)| * ρ(H)^{2ℓ}` on any connected finite graph `H`. -/
private lemma coveringParityClosedWalkCount_le_card_mul_adjSpectralRadius_pow {W : Type*}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (ℓ : ℕ) :
    (coveringParityClosedWalkCount H (2 * ℓ) : ℝ) ≤
      (Fintype.card W : ℝ) * H.adjSpectralRadius ^ (2 * ℓ) := by
  classical
  have hcov_le : coveringParityClosedWalkCount H (2 * ℓ) ≤ parityClosedWalkCount H (2 * ℓ) := by
    rw [coveringParityClosedWalkCount_def, parityClosedWalkCount_def]
    exact Finset.card_le_card fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hpar_eq : (parityClosedWalkCount H (2 * ℓ) : ℝ) =
      ((2 : ℝ)⁻¹ ^ #H.edgeFinset) *
        ∑ π : EdgeSign H, ∑ i : Fin (Fintype.card W), (signedAdjEigenvalues H π i) ^ (2 * ℓ) := by
    have hC := parityClosedWalkCount_eq_avg_signedSpectralMoment H (2 * ℓ)
    simp_rw [signedSpectralMoment_eq_sum_eigenvalues_pow] at hC
    apply Complex.ofReal_injective
    push_cast at hC ⊢
    exact hC
  have hterm_le : ∀ (π : EdgeSign H) (i : Fin (Fintype.card W)),
      (signedAdjEigenvalues H π i) ^ (2 * ℓ) ≤ H.adjSpectralRadius ^ (2 * ℓ) := fun π i ↦ by
    rw [pow_mul, pow_mul, ← sq_abs]
    have hle : |signedAdjEigenvalues H π i| ≤ H.adjSpectralRadius :=
      (abs_signedAdjEigenvalues_le_signedSpectralRadius H π i).trans
        (signedSpectralRadius_le_adjSpectralRadius hconn π)
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hle 2) ℓ
  have hsum_le : (∑ π : EdgeSign H,
        ∑ i : Fin (Fintype.card W), (signedAdjEigenvalues H π i) ^ (2 * ℓ)) ≤
      ((2 : ℝ) ^ #H.edgeFinset) * ((Fintype.card W : ℝ) * H.adjSpectralRadius ^ (2 * ℓ)) := by
    calc
      (∑ π : EdgeSign H, ∑ i : Fin (Fintype.card W), (signedAdjEigenvalues H π i) ^ (2 * ℓ))
          ≤ ∑ _π : EdgeSign H,
              ∑ _i : Fin (Fintype.card W), H.adjSpectralRadius ^ (2 * ℓ) :=
            Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun i _ ↦ hterm_le π i
      _ = ((2 : ℝ) ^ #H.edgeFinset) * ((Fintype.card W : ℝ) * H.adjSpectralRadius ^ (2 * ℓ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, fintypeCard_edgeSign,
            nsmul_eq_mul]
          push_cast
          ring
  refine (Nat.cast_le.mpr hcov_le).trans ?_
  rw [hpar_eq]
  calc
    ((2 : ℝ)⁻¹ ^ #H.edgeFinset) *
        (∑ π : EdgeSign H, ∑ i : Fin (Fintype.card W), (signedAdjEigenvalues H π i) ^ (2 * ℓ))
        ≤ ((2 : ℝ)⁻¹ ^ #H.edgeFinset) *
            (((2 : ℝ) ^ #H.edgeFinset) *
              ((Fintype.card W : ℝ) * H.adjSpectralRadius ^ (2 * ℓ))) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (by norm_num) _)
    _ = (Fintype.card W : ℝ) * H.adjSpectralRadius ^ (2 * ℓ) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

/-- Proper-subgraph negligibly: for any `H : ConnectedEdgeSubgraph G` on connected nontrivial `G`
with `H.1 ≠ ⊤`, `p_{2ℓ}(H) / ρ(G)^{2ℓ} → 0` as `ℓ → ∞`. -/
private lemma tendsto_coveringParityClosedWalkCount_div_zero_of_ne_top {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (H : ConnectedEdgeSubgraph G) (hne_top : H.1 ≠ ⊤) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ (coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) /
        G.adjSpectralRadius ^ (2 * ℓ))
      Filter.atTop (nhds 0) := by
  classical
  have hρ_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos_of_connected_nontrivial hG
  have : Nonempty H.1.verts := H.2.1.nonempty
  have hlt : H.1.coe.adjSpectralRadius < G.adjSpectralRadius :=
    hG.adjSpectralRadius_coe_lt_of_ne_top hne_top
  have hratio_nn : 0 ≤ (H.1.coe.adjSpectralRadius / G.adjSpectralRadius) ^ 2 := sq_nonneg _
  have hratio_lt : (H.1.coe.adjSpectralRadius / G.adjSpectralRadius) ^ 2 < 1 := by
    have h1 : H.1.coe.adjSpectralRadius / G.adjSpectralRadius < 1 := (div_lt_one hρ_pos).mpr hlt
    have h0 : 0 ≤ H.1.coe.adjSpectralRadius / G.adjSpectralRadius :=
      div_nonneg H.1.coe.adjSpectralRadius_nonneg hρ_pos.le
    nlinarith
  have hupper : Filter.Tendsto
      (fun ℓ : ℕ ↦ (Fintype.card H.1.verts : ℝ) *
        ((H.1.coe.adjSpectralRadius / G.adjSpectralRadius) ^ 2) ^ ℓ)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun ℓ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos.le _)) (fun ℓ ↦ ?_)
  have hbound := coveringParityClosedWalkCount_le_card_mul_adjSpectralRadius_pow H.2.1 ℓ
  calc
    (coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ)
        ≤ ((Fintype.card H.1.verts : ℝ) * H.1.coe.adjSpectralRadius ^ (2 * ℓ)) /
            G.adjSpectralRadius ^ (2 * ℓ) :=
          div_le_div_of_nonneg_right hbound (pow_nonneg hρ_pos.le _)
    _ = (Fintype.card H.1.verts : ℝ) *
          ((H.1.coe.adjSpectralRadius / G.adjSpectralRadius) ^ 2) ^ ℓ := by
        rw [mul_div_assoc, ← div_pow, pow_mul]

/-- Lemma 7.1 (`sp21feb.tex`:801–806): for any connected graph `G` on a
nontrivial finite vertex set and `3 ≤ k`,
`n_ρ(G^{(k)}) = 2^(|E| - |V|) * k^(|E|(k - 3) + |V|) * lim_{ℓ → ∞} (P_{2ℓ}(G) / ρ(G)^{2ℓ})`. -/
theorem tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦
        (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
          (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V) *
          ((parityClosedWalkCount G (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ)))
      Filter.atTop (nhds (spectralRadiusTotalMult G k : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  have hedge_G : G.edgeSet.Nonempty := by
    obtain ⟨p⟩ := hG.preconnected u₀ v₀
    cases p with
    | nil => exact absurd rfl huv₀
    | @cons _ w _ hadj _ => exact ⟨s(u₀, w), G.mem_edgeSet.mpr hadj⟩
  let Htop : ConnectedEdgeSubgraph G :=
    ⟨⊤, SimpleGraph.Subgraph.topIso.connected_iff.mpr hG, by
      obtain ⟨e, he⟩ := hedge_G
      induction e using Sym2.ind with
      | _ a b => exact ⟨s(a, b), (⊤ : G.Subgraph).mem_edgeSet.mpr (G.mem_edgeSet.mp he)⟩⟩
  set Ck : ℝ := (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
    (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V)
  set Kpref : ℝ := ((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1))
  have hCk_eq : Kpref * powerMomentWeight (Fintype.card V) #G.edgeFinset k = Ck := by
    rw [powerMomentWeight_def]
    have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hK_ne : Kpref ≠ 0 := pow_ne_zero _ hk1_ne
    have hk_exp : ((#G.edgeFinset : ℤ) * ((k : ℤ) - 3) + (Fintype.card V : ℤ)) =
        ((#G.edgeFinset * (k - 3) + Fintype.card V : ℕ) : ℤ) := by
      have hk3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := Int.ofNat_sub hk
      push_cast [hk3]; ring
    rw [hk_exp, zpow_natCast]
    dsimp only [Kpref, Ck]
    field_simp [hK_ne]
  have hP_sum : ∀ ℓ : ℕ, 1 ≤ ℓ →
      (parityClosedWalkCount G (2 * ℓ) : ℝ) =
        ∑ H : ConnectedEdgeSubgraph G, (coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) := by
    intro ℓ hℓ
    rw [parityClosedWalkCount_eq_sum_connectedEdgeSubgraph G (by omega : 1 ≤ 2 * ℓ),
      Nat.mul_div_cancel_left ℓ (by omega : 0 < 2)]
    push_cast
    refine Finset.sum_subset (Finset.subset_univ _) fun H _ hnot ↦ ?_
    have hgt : ℓ < #H.1.coe.edgeFinset := by
      have hcard : Nat.card H.1.coe.edgeSet = #H.1.coe.edgeFinset := by
        simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
      have : ¬ Nat.card H.1.coe.edgeSet ≤ ℓ := fun hle ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      omega
    rw [coveringParityClosedWalkCount_eq_zero_of_lt H.1.coe (by omega), Nat.cast_zero]
  have hS_sum : ∀ ℓ : ℕ, 1 ≤ ℓ →
      powerMomentFormula G k (ℓ * k) =
        ∑ H : ConnectedEdgeSubgraph G,
          Kpref * powerMomentWeight (Fintype.card H.1.verts) #H.1.coe.edgeFinset k *
            (coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) := by
    intro ℓ hℓ
    have hC : (powerMomentFormula G k (ℓ * k) : ℂ) =
        ∑ H : ConnectedEdgeSubgraph G,
          ((Kpref * powerMomentWeight (Fintype.card H.1.verts) #H.1.coe.edgeFinset k *
            (coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) : ℝ) : ℂ) := by
      rw [← powerSpectralMoment_eq_powerMomentFormula G hk (Nat.mul_pos hℓ (by omega)),
        powerSpectralMoment_eq_sum_connectedEdgeSubgraph G (by omega : 2 ≤ k)
          (Nat.mul_pos hℓ (by omega)),
        card_powerVert G k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [hypergraphMomentCoeff_powerHypergraph_eq H.2.1
        (ConnectedEdgeSubgraph.edgeFinset_nonempty H) hk hℓ]
      have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      dsimp only [Kpref]
      push_cast [hk1]
      ring
    exact_mod_cast hC
  let diffTerm : ConnectedEdgeSubgraph G → ℕ → ℝ := fun H ℓ ↦
    (Kpref * powerMomentWeight (Fintype.card H.1.verts) #H.1.coe.edgeFinset k - Ck) *
      ((coveringParityClosedWalkCount H.1.coe (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ))
  have hdiff_zero : Filter.Tendsto (fun ℓ : ℕ ↦ ∑ H : ConnectedEdgeSubgraph G, diffTerm H ℓ)
      Filter.atTop (nhds 0) := by
    have hsum0 : (∑ _H : ConnectedEdgeSubgraph G, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← hsum0]
    refine tendsto_sum_finset Finset.univ diffTerm (fun _ ↦ 0) fun H _ ↦ ?_
    by_cases htop : H.1 = ⊤
    · have hH_eq : H = Htop := Subtype.ext htop
      subst hH_eq
      have hv_card : Fintype.card Htop.1.verts = Fintype.card V :=
        Fintype.card_congr SimpleGraph.Subgraph.topIso.toEquiv
      have hterm0 : diffTerm Htop = fun _ ↦ 0 := funext fun ℓ ↦ by
        dsimp only [diffTerm]
        have hCk' := hCk_eq
        simp only [hv_card, SimpleGraph.edgeFinset, Set.toFinset_card,
          ← Nat.card_eq_fintype_card] at hCk' ⊢
        rw [Nat.card_congr SimpleGraph.Subgraph.topIso.mapEdgeSet, hCk', sub_self, zero_mul]
      rw [hterm0]
      exact tendsto_const_nhds
    · simpa only [diffTerm, mul_zero] using
        tendsto_const_nhds.mul
          (tendsto_coveringParityClosedWalkCount_div_zero_of_ne_top hG H htop)
  have hev_diff : (fun ℓ : ℕ ↦
        powerMomentFormula G k (ℓ * k) / G.adjSpectralRadius ^ (2 * ℓ) -
          ∑ H : ConnectedEdgeSubgraph G, diffTerm H ℓ)
      =ᶠ[Filter.atTop]
      (fun ℓ : ℕ ↦ Ck * ((parityClosedWalkCount G (2 * ℓ) : ℝ) /
        G.adjSpectralRadius ^ (2 * ℓ))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩
    dsimp only
    rw [hS_sum ℓ hℓ, hP_sum ℓ hℓ, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    dsimp only [diffTerm]
    ring
  simpa only [sub_zero] using
    ((tendsto_powerMomentFormula_div_pow_adjSpectralRadius hG hk).sub hdiff_zero).congr' hev_diff

/-- Sharpness of `[Nontrivial V]` in Lemma 7.1: on the single-vertex connected graph
`K_1 = (⊥ : SimpleGraph (Fin 1))`, `ρ(K_1) = 0` and `n_ρ(K_1^{(k)}) = 1`, whereas the scaled
ratio `2^(|E| - |V|) * k^(|E|(k - 3) + |V|) * (P_{2ℓ}(K_1) / ρ(K_1)^{2ℓ})` tends to `0 ≠ 1`. -/
theorem lemma_7_1_counterexample_K1 {k : ℕ} (hk : 3 ≤ k) :
    let G : SimpleGraph (Fin 1) := ⊥
    G.Connected ∧ G.adjSpectralRadius = 0 ∧
      (spectralRadiusTotalMult G k : ℝ) = 1 ∧
      Filter.Tendsto
        (fun ℓ : ℕ ↦
          (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card (Fin 1) : ℤ)) *
            (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card (Fin 1)) *
            ((parityClosedWalkCount G (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ)))
        Filter.atTop (nhds 0) ∧
      (spectralRadiusTotalMult G k : ℝ) ≠ 0 := by
  classical
  let G : SimpleGraph (Fin 1) := ⊥
  have hconn : G.Connected :=
    ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  have hρ : G.adjSpectralRadius = 0 := SimpleGraph.adjSpectralRadius_bot
  have hedge_empty : IsEmpty G.edgeSet :=
    ⟨fun ⟨e₀, he₀⟩ ↦ by
      induction e₀ using Sym2.ind with
      | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he₀) (Subsingleton.elim u v)⟩
  let _ : Unique (PowerVert G k) :=
    { default := Sum.inl 0
      uniq := fun x ↦ by
        cases x with
        | inl u => exact congrArg Sum.inl (Subsingleton.elim u 0)
        | inr p => exact hedge_empty.elim p.1 }
  have hA0 : powerAdjTensorC G k = 0 := by
    ext m
    rw [powerAdjTensorC_apply, powerAdjTensor_def, Hypergraph.adjTensor_apply, Pi.zero_apply]
    have hnot : Set.range m ∉ (powerHypergraph G k).edgeSet := by
      rw [mem_edgeSet_powerHypergraph_iff]
      rintro ⟨e, -⟩
      exact hedge_empty.elim e
    split_ifs; rfl
  have hρk0 : powerSpectralRadius G k = 0 := by
    have h := powerSpectralRadius_pow_eq_adjSpectralRadius_sq hconn hk
    rw [hρ, zero_pow (by norm_num)] at h
    exact eq_zero_of_pow_eq_zero h
  have hmult1 : (spectralRadiusTotalMult G k : ℝ) = 1 := by
    rw [spectralRadiusTotalMult_def, powerCharpoly_eq_charpoly,
      Hypermatrix.charpoly_of_unique (by omega : 2 ≤ k) (powerAdjTensorC G k),
      hA0, Pi.zero_apply, map_zero, sub_zero, Polynomial.roots_X, hρk0]
    simp [Multiset.filter_singleton]
  have htend : Filter.Tendsto
      (fun ℓ : ℕ ↦
        (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card (Fin 1) : ℤ)) *
          (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card (Fin 1)) *
          ((parityClosedWalkCount G (2 * ℓ) : ℝ) / G.adjSpectralRadius ^ (2 * ℓ)))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
    have h2ℓ : 2 * ℓ ≠ 0 := by omega
    simp [hρ, zero_pow h2ℓ]
  refine ⟨hconn, hρ, hmult1, htend, ?_⟩
  rw [hmult1]
  norm_num

/-- Exact formula for the total spectral-radius multiplicity `n_ρ(G^{(k)})`: for any connected
graph `G` on a nontrivial finite vertex set and `3 ≤ k`,
`spectralRadiusTotalMult G k = k ^ (#G.edgeFinset * (k - 3) + Fintype.card V)`. -/
theorem spectralRadiusTotalMult_eq {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ} (hk : 3 ≤ k) :
    spectralRadiusTotalMult G k = k ^ (#G.edgeFinset * (k - 3) + Fintype.card V) := by
  have hlim1 := tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult hG hk
  have hlim2 :=
    (tendsto_const_nhds (x := (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
      (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V))).mul
      (tendsto_parityClosedWalkCount_div_pow_adjSpectralRadius hG)
  have heqR := tendsto_nhds_unique hlim1 hlim2
  have hcancel : (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
      (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V) *
      (2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ)) =
      ((k ^ (#G.edgeFinset * (k - 3) + Fintype.card V) : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        (2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h0 : ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) +
          ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ)) = 0 := by ring
      rw [h0, zpow_zero]
    calc
      (2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
          (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V) *
          (2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ))
          = ((2 : ℝ) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
              (2 : ℝ) ^ ((Fintype.card V : ℤ) - (#G.edgeFinset : ℤ))) *
              (k : ℝ) ^ (#G.edgeFinset * (k - 3) + Fintype.card V) := by ring
      _ = ((k ^ (#G.edgeFinset * (k - 3) + Fintype.card V) : ℕ) : ℝ) := by
          rw [h2, one_mul, Nat.cast_pow]
  rw [hcancel] at heqR
  exact_mod_cast heqR

/-- Theorem 7.2 (`sp21feb.tex`:851–854): for every finite connected graph `G`
and every `k ≥ 3`, the algebraic multiplicity of the spectral radius `powerSpectralRadius G k` as a
root of `powerCharpoly G k` equals `k ^ (#G.edgeFinset * (k - 3) + Fintype.card V - 1)`. -/
theorem algMultiplicity_powerSpectralRadius_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ} (hk : 3 ≤ k) :
    (powerCharpoly G k).rootMultiplicity (powerSpectralRadius G k : ℂ) =
      k ^ (#G.edgeFinset * (k - 3) + Fintype.card V - 1) := by
  classical
  have : Nonempty V := hG.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases hnt : Nontrivial V
  · have hm : spectralRadiusTotalMult G k =
        k * (powerAdjTensorC G k).algMultiplicity (powerSpectralRadius G k : ℂ) :=
      (spectralRadiusTotalMult_eq_mul_algMultiplicity hG hk).2
    rw [spectralRadiusTotalMult_eq hG hk] at hm
    have hpow : k ^ (#G.edgeFinset * (k - 3) + Fintype.card V) =
        k * k ^ (#G.edgeFinset * (k - 3) + Fintype.card V - 1) := by
      rw [← pow_succ', show #G.edgeFinset * (k - 3) + Fintype.card V - 1 + 1 =
        #G.edgeFinset * (k - 3) + Fintype.card V by omega]
    rw [hpow] at hm
    rw [powerCharpoly_eq_charpoly, ← Hypermatrix.algMultiplicity_def]
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hm).symm
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hcardV : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr
      ⟨Classical.choice hG.nonempty, fun y ↦ Subsingleton.elim y _⟩
    have hedge_empty : IsEmpty G.edgeSet :=
      ⟨fun ⟨e₀, he₀⟩ ↦ by
        induction e₀ using Sym2.ind with
        | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he₀) (Subsingleton.elim u v)⟩
    have hcardE : #G.edgeFinset = 0 := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_zero]
    let v₀ : V := Classical.choice hG.nonempty
    let _ : Unique (PowerVert G k) :=
      { default := Sum.inl v₀
        uniq := fun x ↦ by
          cases x with
          | inl u => exact congrArg Sum.inl (Subsingleton.elim u v₀)
          | inr p => exact hedge_empty.elim p.1 }
    have hA0 : powerAdjTensorC G k = 0 := by
      ext m
      rw [powerAdjTensorC_apply, powerAdjTensor_def, Hypergraph.adjTensor_apply, Pi.zero_apply]
      have hnot : Set.range m ∉ (powerHypergraph G k).edgeSet := by
        rw [mem_edgeSet_powerHypergraph_iff]
        rintro ⟨e, -⟩
        exact hedge_empty.elim e
      split_ifs; rfl
    have hρ0 : powerSpectralRadius G k = 0 := by
      have h := powerSpectralRadius_pow_eq_adjSpectralRadius_sq hG hk
      let φ : G ≃g (⊥ : SimpleGraph V) :=
        { toEquiv := Equiv.refl V
          map_rel_iff' := by intro a b; simp [Subsingleton.elim a b] }
      rw [φ.adjSpectralRadius_eq, SimpleGraph.adjSpectralRadius_bot, zero_pow (by norm_num)] at h
      exact eq_zero_of_pow_eq_zero h
    rw [powerCharpoly_eq_charpoly,
      Hypermatrix.charpoly_of_unique (by omega : 2 ≤ k) (powerAdjTensorC G k),
      hA0, Pi.zero_apply, map_zero, sub_zero, hρ0, Complex.ofReal_zero, hcardE, hcardV]
    simpa using Polynomial.rootMultiplicity_X_sub_C (x := (0 : ℂ)) (y := (0 : ℂ))

end Papers.arxiv_2302_10496
