module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units

/-!
# $q$-Multisection Convergence, Truncated Multisections, and Double-Indexed Multisections

This module formalizes the convergence proofs for base-$2$ and base-$b$ $q$-multisections
(Section 2, Propositions 2.1–2.2, including the base-$3$ sharpness counterexample), finite-shift
truncated multisections (Section 4, Proposition 4.1), and double-indexed 2D base-$2$
multisections (Section 5, Proposition 5.1) of C. Vignat and M. Milgram, *"Curious multisection
identities by index factorization"* (`arXiv:2305.17585`,
`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Topology

section ConvergenceHelpers

private def natSuccSubtypeEquiv : {m : ℕ // 1 ≤ m} ≃ ℕ where
  toFun m := m.1 - 1
  invFun m := ⟨m + 1, Nat.succ_pos m⟩
  left_inv m := Subtype.ext (Nat.sub_add_cancel m.2)
  right_inv m := Nat.add_sub_cancel m 1

private lemma natSuccSubtypeEquiv_symm_apply (m : ℕ) :
    (natSuccSubtypeEquiv.symm m).1 = m + 1 := rfl


private def tripleToIcoEquiv (b : ℕ) :
    ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ≃ (ℕ × ℕ) × {r : ℕ // r ∈ Finset.Ico 1 b} where
  toFun p := ((p.1, p.2.2), ⟨p.2.1.1, Finset.mem_Ico.mpr p.2.1.2⟩)
  invFun q := (q.1.1, ⟨q.2.1, Finset.mem_Ico.mp q.2.2⟩, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl


private lemma hasSum_log_of_hasProd_pos {ι : Type*} {f : ι → ℝ} {P : ℝ}
    (hf : ∀ i, 0 < f i) (hP : 0 < P) (h : HasProd f P) :
    HasSum (fun i ↦ Real.log (f i)) (Real.log P) :=
  ((Real.continuousAt_log hP.ne').tendsto.comp h).congr fun _ ↦
    Real.log_prod fun i _ ↦ (hf i).ne'


@[to_additive]
private lemma hasProd_Icc_tendsto_of_hasProd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {b : ℕ} (hb : 2 ≤ b) {a : ℕ → M} {P : M} (h : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    Tendsto (fun K : ℕ ↦ ∏ m ∈ Finset.Icc 1 (b ^ K), a m) atTop (𝓝 P) := by
  have hpow : Tendsto (fun K : ℕ ↦ b ^ K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b)
  refine (h.tendsto_prod_nat.comp hpow).congr fun K ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range]
  simp [add_comm]


private lemma units_val_prod {ι G₀ : Type*} [CommGroupWithZero G₀] (s : Finset ι) (f : ι → G₀ˣ) :
    ((∏ i ∈ s, f i : G₀ˣ) : G₀) = ∏ i ∈ s, (f i : G₀) :=
  map_prod (Units.coeHom G₀) f s


private lemma hasProd_units_iff {G₀ : Type*} [CommGroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousInv₀ G₀] {ι : Type*} {f : ι → G₀ˣ} {P : G₀ˣ} :
    HasProd f P ↔ HasProd (fun i ↦ (f i : G₀)) (P : G₀) :=
  (Units.isEmbedding_val₀.toIsInducing.hasProd_iff (g := Units.coeHom G₀) f P).symm


private noncomputable def unitsSeq {G₀ : Type*} [CommGroupWithZero G₀] (a : ℕ → G₀)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) : ℕ → G₀ˣ :=
  fun m ↦ if h : 1 ≤ m then Units.mk0 (a m) (ha m h) else 1

private lemma unitsSeq_val {G₀ : Type*} [CommGroupWithZero G₀] (a : ℕ → G₀)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (unitsSeq a ha m : G₀) = a m := by
  simp [unitsSeq, hm]


private lemma base_c_pos {b : ℕ} (p : ℕ × ℕ) {k : ℕ} (hk : k ∈ Finset.Ico 1 b) :
    1 ≤ (b * (p.2 + 1) - k) * b ^ p.1 := by
  have hk' := Finset.mem_Ico.mp hk
  exact Nat.mul_pos (Nat.sub_pos_of_lt (hk'.2.trans_le
    (Nat.le_mul_of_pos_right b (Nat.succ_pos _)))) (Nat.pow_pos (by omega))


private lemma base_d_pos {b : ℕ} (hb : 2 ≤ b) (p : ℕ × ℕ) : 1 ≤ b * (p.2 + 1) * b ^ p.1 :=
  Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.pow_pos (by omega))


end ConvergenceHelpers

section QMultisectionConvergence

private lemma sum_qBlockFinset_baseTwo {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (K : ℕ) (q : R) (a : ℕ → E) :
    ∑ p ∈ qBlockFinset 2 K, q ^ p.1 •
      (a ((2 * p.2 + 1) * 2 ^ p.1) - (q - 1) • a ((2 * p.2 + 2) * 2 ^ p.1)) =
      ∑ m ∈ Finset.Icc 1 (2 ^ K), a m - q ^ K • a (2 ^ K) := by
  have h := sum_qBlockFinset (b := 2) (by omega) K q a
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa [hIco, mul_add] using h

private lemma prod_qBlockFinset_zpow_baseTwo {G : Type*} [CommGroup G]
    (K : ℕ) (q : ℤ) (a : ℕ → G) :
    ∏ p ∈ qBlockFinset 2 K,
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1) =
      (∏ m ∈ Finset.Icc 1 (2 ^ K), a m) / a (2 ^ K) ^ (q ^ K) := by
  have h := prod_qBlockFinset_zpow (b := 2) (by omega) K q a
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa [hIco, mul_add] using h

private lemma baseTwo_qLim_eq_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (q e : ℤ) (c : ℕ → G) (L : G)
    (hX_lim : Tendsto (fun K : ℕ ↦ (c (2 ^ K) ^ (q ^ K)) ^ e) atTop (𝓝 L))
    (hterm : Tendsto (fun K : ℕ ↦
      ((c (2 ^ K) / c (2 ^ (K + 1)) ^ (q - 1)) ^ (q ^ K)) ^ e) atTop (𝓝 1)) :
    L = 1 := by
  by_cases hq : q = 0
  · subst hq
    exact tendsto_nhds_unique hX_lim (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨1, fun K hK ↦ by dsimp only; rw [zero_pow (by omega), zpow_zero, one_zpow]⟩))
  · have h1 : Tendsto (fun K : ℕ ↦
        (((c (2 ^ K) / c (2 ^ (K + 1)) ^ (q - 1)) ^ (q ^ K)) ^ e) ^ q) atTop (𝓝 1) := by
      simpa [one_zpow] using hterm.zpow q
    have h2 : Tendsto (fun K : ℕ ↦
        (((c (2 ^ K) / c (2 ^ (K + 1)) ^ (q - 1)) ^ (q ^ K)) ^ e) ^ q) atTop (𝓝 L) := by
      have hcomb := (hX_lim.zpow q).div' ((hX_lim.comp (tendsto_add_atTop_nat 1)).zpow (q - 1))
      rw [show L ^ q / L ^ (q - 1) = L by
        rw [zpow_sub_one, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm L (L ^ q)⁻¹,
          ← mul_assoc, mul_inv_cancel, one_mul]] at hcomb
      refine hcomb.congr fun K ↦ ?_
      dsimp only [Function.comp_def]
      simp only [div_zpow, ← zpow_mul, pow_succ]
      refine congrArg₂ (· / ·) (congrArg _ (by ring)) (congrArg _ (by ring))
    exact tendsto_nhds_unique h2 h1

/-- General base-$b$ ($b \ge 2$) additive $q$-multisection convergence assuming `HasSum` of the
original series, `HasSum` of the $q$-multisection series, and vanishing of `q ^ K • a (b ^ K)`. -/
theorem hasSum_qMultisection {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {b : ℕ} (hb : 2 ≤ b) (q : 𝕜) (a : ℕ → E) {S T : E}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))) T)
    (hbd : Tendsto (fun K : ℕ ↦ q ^ K • a (b ^ K)) atTop (𝓝 0)) :
    T = S := by
  have hS_block := hasSum_Icc_tendsto_of_hasSum hb ha
  have hT_block := hT.comp (tendsto_qBlockFinset_atTop hb)
  have hlim : Tendsto (fun K : ℕ ↦ ∑ p ∈ qBlockFinset b K, q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))) atTop (𝓝 (S - 0)) :=
    (hS_block.sub hbd).congr fun K ↦ (sum_qBlockFinset (by omega) K q a).symm
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hT_block hlim

/-- Base-$b$ ($b \ge 2$) additive $q$-multisection convergence for `‖q‖ ≤ 1`, discharging the
boundary limit automatically. -/
theorem hasSum_qMultisection_of_norm_le_one {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {b : ℕ} (hb : 2 ≤ b) {q : 𝕜} (hq : ‖q‖ ≤ 1)
    (a : ℕ → E) {S T : E}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      ((∑ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) -
        (q - 1) • a (b * (p.2 + 1) * b ^ p.1))) T) :
    T = S := by
  refine hasSum_qMultisection hb q a ha hT ?_
  have ha0 : Tendsto (fun m : ℕ ↦ a (m + 1)) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ ha.summable.tendsto_cofinite_zero
  have hpow : Tendsto (fun K : ℕ ↦ b ^ K - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ (tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b)) (N + 1)).imp fun K₀ hK₀ K hK ↦
        by have := hK₀ K hK; omega
  have ha_pow : Tendsto (fun K : ℕ ↦ a (b ^ K)) atTop (𝓝 0) :=
    (ha0.comp hpow).congr fun K ↦ by
      dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel (Nat.pow_pos (by omega))]
  rw [tendsto_zero_iff_norm_tendsto_zero] at ha_pow ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) ha_pow
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

/-- Unconditional base-$2$ additive $q$-multisection convergence for **every** scalar `q : 𝕜`. -/
theorem hasSum_qMultisection_baseTwo {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (q : 𝕜) (a : ℕ → E) {S T : E}
    (ha : HasSum (fun m : ℕ ↦ a (m + 1)) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 •
      (a ((2 * p.2 + 1) * 2 ^ p.1) - (q - 1) • a ((2 * p.2 + 2) * 2 ^ p.1))) T) :
    T = S := by
  have hS_block := hasSum_Icc_tendsto_of_hasSum (by omega : 2 ≤ 2) ha
  have hT_block := hT.comp (tendsto_qBlockFinset_atTop (by omega : 2 ≤ 2))
  have hbd_lim : Tendsto (fun K : ℕ ↦ q ^ K • a (2 ^ K)) atTop (𝓝 (S - T)) :=
    (hS_block.sub hT_block).congr fun K ↦ by
      dsimp only [Function.comp_def]; rw [sum_qBlockFinset_baseTwo K q a]; abel
  by_cases hq : q = 0
  · subst hq
    have hzero : Tendsto (fun K : ℕ ↦ (0 : 𝕜) ^ K • a (2 ^ K)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ by
        dsimp only; rw [zero_pow (by omega), zero_smul]⟩)
    exact (sub_eq_zero.mp (tendsto_nhds_unique hbd_lim hzero)).symm
  · have hcof : Tendsto (fun K : ℕ ↦ (K, (0 : ℕ))) atTop cofinite :=
      Nat.cofinite_eq_atTop ▸
        Function.Injective.tendsto_cofinite fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hterm_zero : Tendsto (fun K : ℕ ↦
        q ^ K • (a (2 ^ K) - (q - 1) • a (2 ^ (K + 1)))) atTop (𝓝 0) :=
      (hT.summable.tendsto_cofinite_zero.comp hcof).congr fun K ↦ by simp [pow_succ']
    have h1 : Tendsto (fun K : ℕ ↦
        q • (q ^ K • (a (2 ^ K) - (q - 1) • a (2 ^ (K + 1))))) atTop (𝓝 0) := by
      simpa [smul_zero] using (tendsto_const_nhds (x := q)).smul hterm_zero
    have h2 : Tendsto (fun K : ℕ ↦
        q • (q ^ K • (a (2 ^ K) - (q - 1) • a (2 ^ (K + 1))))) atTop (𝓝 (S - T)) := by
      have hcomb := ((tendsto_const_nhds (x := q)).smul hbd_lim).sub
        ((tendsto_const_nhds (x := q - 1)).smul (hbd_lim.comp (tendsto_add_atTop_nat 1)))
      rw [show q • (S - T) - (q - 1) • (S - T) = S - T by
        rw [← sub_smul, sub_sub_cancel, one_smul]] at hcomb
      refine hcomb.congr fun K ↦ ?_
      dsimp only [Function.comp_def]
      simp only [smul_sub, smul_smul]
      rw [show q * (q ^ K * (q - 1)) = (q - 1) * q ^ (K + 1) by rw [pow_succ']; ring]
    exact (sub_eq_zero.mp (tendsto_nhds_unique h2 h1)).symm

/-- Sharpness counterexample for `b = 3, q = 2`: `a (3 ^ r) = 2 ^ (-r)` gives
$\sum_{m \ge 1} a_m = 2$ unconditionally, block sums converging to $1 \neq 2$, and boundary term
$2^K a_{3^K} = 1$. -/
theorem exists_qBlockFinset_counterexample_baseThree :
    ∃ a : ℕ → ℝ,
      HasSum (fun m : ℕ ↦ a (m + 1)) 2 ∧
      Tendsto (fun K : ℕ ↦ ∑ p ∈ qBlockFinset 3 K, (2 : ℝ) ^ p.1 *
        ((∑ k ∈ Finset.Ico 1 3, a ((3 * (p.2 + 1) - k) * 3 ^ p.1)) -
          ((2 : ℝ) - 1) * a (3 * (p.2 + 1) * 3 ^ p.1))) atTop (𝓝 1) ∧
      Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ K * a (3 ^ K)) atTop (𝓝 1) := by
  classical
  let a : ℕ → ℝ := fun m ↦ if h : ∃ r : ℕ, m = 3 ^ r then (2 : ℝ)⁻¹ ^ h.choose else 0
  have ha_pow : ∀ r : ℕ, a (3 ^ r) = (2 : ℝ)⁻¹ ^ r := fun r ↦ by
    have hex : ∃ k : ℕ, 3 ^ r = 3 ^ k := ⟨r, rfl⟩
    change (if h : ∃ k, 3 ^ r = 3 ^ k then (2 : ℝ)⁻¹ ^ h.choose else 0) = (2 : ℝ)⁻¹ ^ r
    simp only [hex, ↓reduceDIte]
    rw [Nat.pow_right_injective (by omega : 1 < 3) hex.choose_spec.symm]
  have ha_zero : ∀ m : ℕ, (∀ r : ℕ, m ≠ 3 ^ r) → a m = 0 := fun m hm ↦ by
    have hnex : ¬ ∃ r : ℕ, m = 3 ^ r := fun ⟨r, hr⟩ ↦ hm r hr
    simp only [a, hnex, ↓reduceDIte]
  have hgeom : HasSum (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ r) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    norm_num
  have ha_sum : HasSum (fun m : ℕ ↦ a (m + 1)) 2 := by
    let f : ℕ → ℕ := fun r ↦ 3 ^ r - 1
    have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
      have h1 : 1 ≤ 3 ^ r₁ := Nat.pow_pos (by omega)
      have h2 : 1 ≤ 3 ^ r₂ := Nat.pow_pos (by omega)
      have heq : 3 ^ r₁ = 3 ^ r₂ := by dsimp only [f] at h; omega
      exact Nat.pow_right_injective (by omega : 1 < 3) heq
    rw [← hf_inj.hasSum_iff]
    · exact hgeom.congr_fun fun r ↦ by
        dsimp only [Function.comp_def, f]; rw [Nat.sub_add_cancel (Nat.pow_pos (by omega)), ha_pow]
    · intro m hm
      exact ha_zero (m + 1) fun r hr ↦ hm ⟨r, by
        have hpos : 1 ≤ 3 ^ r := Nat.pow_pos (by omega)
        dsimp only [f]; omega⟩
  have hIcc_sum : ∀ K : ℕ, ∑ m ∈ Finset.Icc 1 (3 ^ K), a m = 2 - (2 : ℝ)⁻¹ ^ K := fun K ↦ by
    rw [← show ∑ r ∈ Finset.range (K + 1), (2 : ℝ)⁻¹ ^ r = 2 - (2 : ℝ)⁻¹ ^ K by
      rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1), pow_succ]; ring]
    refine (Finset.sum_bij_ne_zero (fun r _ _ ↦ 3 ^ r) ?_ ?_ ?_ ?_).symm
    · exact fun r hr _ ↦ Finset.mem_Icc.mpr ⟨Nat.pow_pos (by omega),
        Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))⟩
    · exact fun _ _ _ _ _ _ h ↦ Nat.pow_right_injective (by omega : 1 < 3) h
    · intro m hm hmz
      by_cases hex : ∃ r : ℕ, m = 3 ^ r
      · rcases hex with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_range.mpr (by
          have := (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp (Finset.mem_Icc.mp hm).2; omega),
          by positivity, rfl⟩
      · exact False.elim (hmz (ha_zero m fun r hr ↦ hex ⟨r, hr⟩))
    · exact fun r _ _ ↦ (ha_pow r).symm
  refine ⟨a, ha_sum, ?_, ?_⟩
  · have htend : Tendsto (fun K : ℕ ↦ (1 : ℝ) - (2 : ℝ)⁻¹ ^ K) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2⁻¹ : ℝ) < 1))
    refine htend.congr fun K ↦ ?_
    have htel := sum_qBlockFinset (b := 3) (by omega) K (2 : ℝ) a
    simp only [smul_eq_mul] at htel
    rw [htel, hIcc_sum K, ha_pow K,
      show (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ K = 1 by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]]
    linarith
  · exact tendsto_const_nhds.congr fun K ↦ by
      rw [ha_pow K, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Unconditional base-$2$ multiplicative $q$-multisection for integer `q : ℤ` in a Hausdorff
commutative topological group. -/
theorem hasProd_qMultisection_baseTwo_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (q : ℤ) (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P := by
  have hP_block := hasProd_Icc_tendsto_of_hasProd (by omega : 2 ≤ 2) ha
  have hQ_block := hQ.comp (tendsto_qBlockFinset_atTop (by omega : 2 ≤ 2))
  have hbd_lim : Tendsto (fun K : ℕ ↦ (a (2 ^ K) ^ (q ^ K)) ^ (1 : ℤ)) atTop (𝓝 (P / Q)) :=
    (hP_block.div' hQ_block).congr fun K ↦ by
      dsimp only [Function.comp_def]
      rw [zpow_one, prod_qBlockFinset_zpow_baseTwo K q a, div_div_eq_mul_div, mul_div_cancel_left]
  have hcof : Tendsto (fun K : ℕ ↦ (K, (0 : ℕ))) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸
      Function.Injective.tendsto_cofinite fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hterm : Tendsto (fun K : ℕ ↦
      ((a (2 ^ K) / a (2 ^ (K + 1)) ^ (q - 1)) ^ (q ^ K)) ^ (1 : ℤ)) atTop (𝓝 1) :=
    (hQ.multipliable.tendsto_cofinite_one.comp hcof).congr fun K ↦ by simp [pow_succ']
  exact (div_eq_one.mp (baseTwo_qLim_eq_one q 1 a (P / Q) hbd_lim hterm)).symm

/-- Unconditional base-$2$ multiplicative $q$-multisection in a Hausdorff `CommGroupWithZero`
with continuous inversion (e.g. `ℂ`), under `a m ≠ 0`, `P ≠ 0`, and `Q ≠ 0`. -/
theorem hasProd_qMultisection_baseTwo_int₀ {G₀ : Type*} [CommGroupWithZero G₀]
    [TopologicalSpace G₀] [ContinuousMul G₀] [ContinuousInv₀ G₀] [T2Space G₀]
    (q : ℤ) (a : ℕ → G₀) (ha : ∀ m, 1 ≤ m → a m ≠ 0) {P Q : G₀} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P := by
  have hPU : HasProd (fun m : ℕ ↦ unitsSeq a ha (m + 1)) (Units.mk0 P hP) :=
    hasProd_units_iff.mpr (by simpa [unitsSeq] using haP)
  have hQU : HasProd (fun p : ℕ × ℕ ↦
      (unitsSeq a ha ((2 * p.2 + 1) * 2 ^ p.1) /
        unitsSeq a ha ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) (Units.mk0 Q hQ) := by
    rw [hasProd_units_iff]
    refine haQ.congr_fun fun p ↦ ?_
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val]
    rw [unitsSeq_val a ha (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))),
      unitsSeq_val a ha (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))]
  exact congrArg Units.val (hasProd_qMultisection_baseTwo_int q (unitsSeq a ha) hPU hQU)

/-- General base-$b$ ($2 ≤ b$) multiplicative $q$-multisection for integer `q : ℤ` in a Hausdorff
commutative topological group under `a (b ^ K) ^ (q ^ K) → 1`. -/
theorem hasProd_qMultisection_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {b : ℕ} (hb : 2 ≤ b) (q : ℤ) (a : ℕ → G) {P Q : G}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (hQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q)
    (hbd : Tendsto (fun K : ℕ ↦ a (b ^ K) ^ (q ^ K)) atTop (𝓝 1)) :
    Q = P := by
  have hlim : Tendsto (fun K : ℕ ↦ (∏ m ∈ Finset.Icc 1 (b ^ K), a m) / a (b ^ K) ^ (q ^ K))
      atTop (𝓝 (P / 1)) := (hasProd_Icc_tendsto_of_hasProd hb ha).div' hbd
  rw [div_one] at hlim
  exact tendsto_nhds_unique (hQ.comp (tendsto_qBlockFinset_atTop hb))
    (hlim.congr fun K ↦ (prod_qBlockFinset_zpow (by omega) K q a).symm)

/-- General base-$b$ ($2 ≤ b$) multiplicative $q$-multisection in a Hausdorff `CommGroupWithZero`
with continuous inversion under `a m ≠ 0`, `P ≠ 0`, `Q ≠ 0`, and `a (b ^ K) ^ (q ^ K) → 1`. -/
theorem hasProd_qMultisection_int₀ {G₀ : Type*} [CommGroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousMul G₀] [ContinuousInv₀ G₀] [T2Space G₀] {b : ℕ} (hb : 2 ≤ b) (q : ℤ)
    (a : ℕ → G₀) (ha : ∀ m, 1 ≤ m → a m ≠ 0) {P Q : G₀} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q)
    (hbd : Tendsto (fun K : ℕ ↦ a (b ^ K) ^ (q ^ K)) atTop (𝓝 1)) :
    Q = P := by
  have hPU : HasProd (fun m : ℕ ↦ unitsSeq a ha (m + 1)) (Units.mk0 P hP) :=
    hasProd_units_iff.mpr (by simpa [unitsSeq] using haP)
  have hQU : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, unitsSeq a ha ((b * (p.2 + 1) - k) * b ^ p.1)) /
        unitsSeq a ha (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) (Units.mk0 Q hQ) := by
    rw [hasProd_units_iff]
    refine haQ.congr_fun fun p ↦ ?_
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, units_val_prod]
    congr 2
    · exact Finset.prod_congr rfl fun k hk ↦ unitsSeq_val a ha (base_c_pos p hk)
    · rw [unitsSeq_val a ha (base_d_pos hb p)]
  have hbdU : Tendsto (fun K : ℕ ↦ unitsSeq a ha (b ^ K) ^ (q ^ K)) atTop (𝓝 1) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.mpr (hbd.congr fun K ↦ by
      dsimp only [Function.comp_def]
      rw [Units.val_zpow_eq_zpow_val, unitsSeq_val a ha (Nat.pow_pos (by omega : 0 < b))])
  exact congrArg Units.val (hasProd_qMultisection_int hb q (unitsSeq a ha) hPU hQU hbdU)

/-- Unconditional base-$2$ positive-real $q$-multisection for every real `q : ℝ`. -/
theorem hasProd_qMultisection_baseTwo_posReal (q : ℝ) (a : ℕ → ℝ) (ha : ∀ m, 1 ≤ m → 0 < a m)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q) :
    Q = P := by
  have hS := hasSum_log_of_hasProd_pos (fun m ↦ ha (m + 1) (Nat.succ_pos m)) hP haP
  have hT_pos : ∀ p : ℕ × ℕ,
      0 < (a ((2 * p.2 + 1) * 2 ^ p.1) / a ((2 * p.2 + 2) * 2 ^ p.1) ^ (q - 1)) ^ (q ^ p.1) :=
    fun p ↦ Real.rpow_pos_of_pos (div_pos
      (ha _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos)))
      (Real.rpow_pos_of_pos (ha _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))) _)) _
  have hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      (Real.log (a ((2 * p.2 + 1) * 2 ^ p.1)) -
        (q - 1) * Real.log (a ((2 * p.2 + 2) * 2 ^ p.1)))) (Real.log Q) := by
    refine (hasSum_log_of_hasProd_pos hT_pos hQ haQ).congr_fun fun p ↦ ?_
    have h1 := ha ((2 * p.2 + 1) * 2 ^ p.1) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))
    have h2 := ha ((2 * p.2 + 2) * 2 ^ p.1) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))
    rw [Real.log_rpow (div_pos h1 (Real.rpow_pos_of_pos h2 _)),
      Real.log_div h1.ne' (Real.rpow_pos_of_pos h2 _).ne', Real.log_rpow h2, mul_comm]
  exact Real.log_injOn_pos hQ hP (hasSum_qMultisection_baseTwo q (fun m ↦ Real.log (a m)) hS hT)

/-- General base-$b$ ($2 ≤ b$) positive-real $q$-multisection under
`a (b ^ K) ^ (q ^ K) → 1`. -/
theorem hasProd_qMultisection_posReal_of_tendsto {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (a : ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (haP : HasProd (fun m : ℕ ↦ a (m + 1)) P)
    (haQ : HasProd (fun p : ℕ × ℕ ↦
      ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1)) Q)
    (hbd : Tendsto (fun K : ℕ ↦ a (b ^ K) ^ (q ^ K)) atTop (𝓝 1)) :
    Q = P := by
  have hS := hasSum_log_of_hasProd_pos (fun m ↦ ha (m + 1) (Nat.succ_pos m)) hP haP
  have hT_pos : ∀ p : ℕ × ℕ,
      0 < ((∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) /
        a (b * (p.2 + 1) * b ^ p.1) ^ (q - 1)) ^ (q ^ p.1) := fun p ↦
    Real.rpow_pos_of_pos (div_pos (Finset.prod_pos (s := Finset.Ico 1 b) fun k hk ↦
      ha _ (base_c_pos p hk)) (Real.rpow_pos_of_pos (ha _ (base_d_pos hb p)) _)) _
  have hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, Real.log (a ((b * (p.2 + 1) - k) * b ^ p.1))) -
        (q - 1) * Real.log (a (b * (p.2 + 1) * b ^ p.1)))) (Real.log Q) := by
    refine (hasSum_log_of_hasProd_pos hT_pos hQ haQ).congr_fun fun p ↦ ?_
    have hprod_pos := Finset.prod_pos (s := Finset.Ico 1 b) fun k hk ↦ ha _ (base_c_pos p hk)
    have hd_pos := ha _ (base_d_pos hb p)
    rw [Real.log_rpow (div_pos hprod_pos (Real.rpow_pos_of_pos hd_pos _)),
      Real.log_div hprod_pos.ne' (Real.rpow_pos_of_pos hd_pos _).ne',
      Real.log_prod (fun k hk ↦ (ha _ (base_c_pos p hk)).ne'), Real.log_rpow hd_pos, mul_comm]
  have hbd_log : Tendsto (fun K : ℕ ↦ q ^ K * Real.log (a (b ^ K))) atTop (𝓝 0) := by
    have hlim := (Real.continuousAt_log one_ne_zero).tendsto.comp hbd
    rw [Real.log_one] at hlim
    refine hlim.congr fun K ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.log_rpow (ha (b ^ K) (Nat.pow_pos (by omega : 0 < b)))]
  exact Real.log_injOn_pos hQ hP
    (hasSum_qMultisection hb q (fun m ↦ Real.log (a m)) hS hT hbd_log)

/-- Branch-safe base-$2$ complex multiplicative $q$-multisection via `Complex.log` and
`Complex.exp` for every `q : ℂ`. -/
theorem hasProd_qMultisection_baseTwo_complex (q : ℂ) (a : ℕ → ℂ) (ha : ∀ m, 1 ≤ m → a m ≠ 0)
    {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      (Complex.log (a ((2 * p.2 + 1) * 2 ^ p.1)) -
        (q - 1) * Complex.log (a ((2 * p.2 + 2) * 2 ^ p.1)))) T) :
    T = S ∧
      HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦
        a ((2 * p.2 + 1) * 2 ^ p.1) ^ (q ^ p.1) *
          a ((2 * p.2 + 2) * 2 ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) := by
  have heq := hasSum_qMultisection_baseTwo q (fun m ↦ Complex.log (a m)) hS hT
  have hP := Complex.hasProd_of_hasSum_log (fun m ↦ ha (m + 1) (Nat.succ_pos m)) hS
  have hQ : HasProd (fun p : ℕ × ℕ ↦
      a ((2 * p.2 + 1) * 2 ^ p.1) ^ (q ^ p.1) *
        a ((2 * p.2 + 2) * 2 ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) := by
    rw [← heq]
    refine hT.cexp.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg,
      Complex.cpow_def_of_ne_zero (ha _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos))),
      Complex.cpow_def_of_ne_zero (ha _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos two_pos)))]
    congr 1 <;> [congr 1; congr 1] <;> ring
  exact ⟨heq, hP, hQ⟩

/-- Branch-safe base-$b$ ($2 ≤ b$) complex multiplicative $q$-multisection via `Complex.log` and
`Complex.exp` under `q ^ K * Complex.log (a (b ^ K)) → 0`. -/
theorem hasProd_qMultisection_complex_of_tendsto {b : ℕ} (hb : 2 ≤ b) (q : ℂ) (a : ℕ → ℂ)
    (ha : ∀ m, 1 ≤ m → a m ≠ 0) {S T : ℂ}
    (hS : HasSum (fun m : ℕ ↦ Complex.log (a (m + 1))) S)
    (hT : HasSum (fun p : ℕ × ℕ ↦ q ^ p.1 *
      ((∑ k ∈ Finset.Ico 1 b, Complex.log (a ((b * (p.2 + 1) - k) * b ^ p.1))) -
        (q - 1) * Complex.log (a (b * (p.2 + 1) * b ^ p.1)))) T)
    (hbd : Tendsto (fun K : ℕ ↦ q ^ K * Complex.log (a (b ^ K))) atTop (𝓝 0)) :
    T = S ∧
      HasProd (fun m : ℕ ↦ a (m + 1)) (Complex.exp S) ∧
      HasProd (fun p : ℕ × ℕ ↦
        (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ (q ^ p.1)) *
          a (b * (p.2 + 1) * b ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) := by
  have heq := hasSum_qMultisection hb q (fun m ↦ Complex.log (a m)) hS hT hbd
  have hP := Complex.hasProd_of_hasSum_log (fun m ↦ ha (m + 1) (Nat.succ_pos m)) hS
  have hQ : HasProd (fun p : ℕ × ℕ ↦
      (∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1) ^ (q ^ p.1)) *
        a (b * (p.2 + 1) * b ^ p.1) ^ (-(q - 1) * q ^ p.1)) (Complex.exp S) := by
    rw [← heq]
    refine hT.cexp.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [mul_sub, Complex.exp_sub, Finset.mul_sum, Complex.exp_sum, div_eq_mul_inv,
      ← Complex.exp_neg]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk ↦ ?_) ?_
    · rw [Complex.cpow_def_of_ne_zero (ha _ (base_c_pos p hk)), mul_comm]
    · rw [Complex.cpow_def_of_ne_zero (ha _ (base_d_pos hb p))]
      ring_nf
  exact ⟨heq, hP, hQ⟩

/-- Ordinary $b$-dissection corollary ($q = 0$): grouping positive integers into consecutive
blocks of length $b \ge 1$ preserves infinite products in any topological commutative monoid. -/
theorem hasProd_dissection_pairs {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] [RegularSpace M] {b : ℕ} (hb : 1 ≤ b) {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun n : ℕ ↦
      (∏ k ∈ Finset.Ico 1 b, a (b * (n + 1) - k)) * a (b * (n + 1))) P := by
  let e : ℕ × Fin b ≃ ℕ :=
    { toFun := fun p ↦ b * p.1 + p.2.1
      invFun := fun m ↦ (m / b, ⟨m % b, Nat.mod_lt m hb⟩)
      left_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.2, add_zero])
        (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
      right_inv := fun m ↦ Nat.div_add_mod m b }
  refine (e.hasProd_iff.mpr ha).prod_fiberwise fun n ↦ ?_
  have hfin := hasProd_fintype (fun r : Fin b ↦ a (b * n + r.1 + 1))
  have hr := prod_range_block_eq_Icc hb 1 (fun m ↦ a (b * n + m))
  simp only [Finset.prod_range_one, mul_one] at hr
  have hnat : ∏ r ∈ Finset.range b, a (b * n + r + 1) =
      ∏ p ∈ Finset.Icc 1 b, a (b * n + p) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun r _ ↦ congrArg a (by ring)
  rw [Fin.prod_univ_eq_prod_range (fun r ↦ a (b * n + r + 1)), hnat, ← hr] at hfin
  have hlim : (∏ k ∈ Finset.Ico 1 b, a (b * n + (b * 1 - k))) * a (b * n + b * 1) =
      (∏ k ∈ Finset.Ico 1 b, a (b * (n + 1) - k)) * a (b * (n + 1)) := by
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
      (by congr 1; rw [mul_one, Nat.mul_succ])
    rw [Finset.mem_Ico] at hk; congr 1; rw [mul_one, Nat.mul_succ]; omega
  rwa [hlim] at hfin

/-- Base-$b$ ($2 ≤ b$) radix-factorization corollary ($q = 1$). -/
theorem hasProd_odd_times_base_pow {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] [RegularSpace M] {b : ℕ} (hb : 2 ≤ b) {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) P ∧
    HasProd (fun p : ℕ × ℕ ↦
      ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) P := by
  have ha_sub : HasProd (fun m : {m : ℕ // 1 ≤ m} ↦ a m.1) P := by
    have hfun : (fun m : {m : ℕ // 1 ≤ m} ↦ a m.1) =
        (fun m : ℕ ↦ a (m + 1)) ∘ natSuccSubtypeEquiv :=
      funext fun m ↦ congrArg a (Nat.sub_add_cancel m.2).symm
    rw [hfun, natSuccSubtypeEquiv.hasProd_iff]
    exact ha
  have hC : HasProd (fun p : ℕ × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (p.2.2 + 1) - p.2.1.1) * b ^ p.1)) P :=
    ((baseFactorEquiv b hb).hasProd_iff.mpr ha_sub).congr_fun fun p ↦ by
      simp only [Function.comp_def, baseFactorEquiv_apply]
  have hC' : HasProd (fun q : (ℕ × ℕ) × {r : ℕ // r ∈ Finset.Ico 1 b} ↦
      a ((b * (q.1.2 + 1) - q.2.1) * b ^ q.1.1)) P :=
    (tripleToIcoEquiv b).symm.hasProd_iff.mpr hC
  have hgrp : HasProd (fun p : ℕ × ℕ ↦
      ∏ k ∈ Finset.Ico 1 b, a ((b * (p.2 + 1) - k) * b ^ p.1)) P := by
    refine hC'.prod_fiberwise fun p ↦ ?_
    simpa only [Finset.prod_coe_sort (Finset.Ico 1 b)
      (fun k ↦ a ((b * (p.2 + 1) - k) * b ^ p.1))] using
      hasProd_fintype (fun r : {r : ℕ // r ∈ Finset.Ico 1 b} ↦
        a ((b * (p.2 + 1) - r.1) * b ^ p.1))
  exact ⟨hC, hgrp⟩

end QMultisectionConvergence

section TruncatedAndDouble

private lemma trunc_comp_eq {α : Type*} {b : ℕ} (hb : 2 ≤ b) (J : ℕ) (g : ℕ → ℕ → α) :
    (fun t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      g t.1.1 ((b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1)) =
      (fun p : ℕ ↦ g (J + multiplicity b (p + 1)) ((p + 1) * b ^ J)) ∘
        ((baseTruncFactorEquiv b hb J).trans natSuccSubtypeEquiv) := by
  funext t
  dsimp only [Function.comp_def, Equiv.trans_apply]
  have hmul : natSuccSubtypeEquiv (baseTruncFactorEquiv b hb J t) + 1 =
      (baseTruncFactorEquiv b hb J t).1 :=
    Nat.sub_add_cancel (baseTruncFactorEquiv b hb J t).2
  rw [hmul, baseTruncFactorEquiv_mul_pow b hb J t,
    (multiplicity_baseTruncFactorEquiv_mul_pow b hb J t).2]

/-- Finite-shift truncated additive multisection ($j \ge J$) for any `b ≥ 2`. -/
theorem hasSum_multisection_ge {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [TopologicalSpace E] {b : ℕ} (hb : 2 ≤ b) (J : ℕ) (φ : ℕ → R) (u : ℕ → E) {S : E} :
    HasSum (fun t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      φ t.1.1 • u ((b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1)) S ↔
    HasSum (fun p : ℕ ↦ φ (J + multiplicity b (p + 1)) • u ((p + 1) * b ^ J)) S := by
  rw [trunc_comp_eq hb J (fun k m ↦ φ k • u m),
    ((baseTruncFactorEquiv b hb J).trans natSuccSubtypeEquiv).hasSum_iff]

/-- Finite-shift truncated multiplicative multisection ($j \ge J$) for integer weights `φ : ℕ → ℤ`
in a commutative topological group. -/
theorem hasProd_multisection_ge_int {G : Type*} [CommGroup G] [TopologicalSpace G]
    {b : ℕ} (hb : 2 ≤ b) (J : ℕ) (φ : ℕ → ℤ) (a : ℕ → G) {P : G} :
    HasProd (fun t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1) ^ φ t.1.1) P ↔
    HasProd (fun p : ℕ ↦ a ((p + 1) * b ^ J) ^ φ (J + multiplicity b (p + 1))) P := by
  rw [trunc_comp_eq hb J (fun k m ↦ a m ^ φ k),
    ((baseTruncFactorEquiv b hb J).trans natSuccSubtypeEquiv).hasProd_iff]

/-- Finite-shift truncated positive-real multiplicative multisection ($j \ge J$) for real weights
`φ : ℕ → ℝ`. -/
theorem hasProd_multisection_ge_posReal {b : ℕ} (hb : 2 ≤ b) (J : ℕ) (φ : ℕ → ℝ) (a : ℕ → ℝ)
    {P : ℝ} :
    HasProd (fun t : {j : ℕ // J ≤ j} × {r : ℕ // 1 ≤ r ∧ r < b} × ℕ ↦
      a ((b * (t.2.2 + 1) - t.2.1.1) * b ^ t.1.1) ^ φ t.1.1) P ↔
    HasProd (fun p : ℕ ↦ a ((p + 1) * b ^ J) ^ φ (J + multiplicity b (p + 1))) P := by
  rw [trunc_comp_eq hb J (fun k m ↦ a m ^ φ k),
    ((baseTruncFactorEquiv b hb J).trans natSuccSubtypeEquiv).hasProd_iff]

/-- Double-indexed 2D base-$2$ additive $q$-multisection in a complete normed vector space over
any normed field, proved slicewise via 1D `hasSum_qMultisection_baseTwo`. -/
theorem hasSum_doubleMultisection_baseTwo {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (q₁ q₂ : 𝕜) (a : ℕ → ℕ → E) {S T : E}
    (ha : HasSum (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) S)
    (hT : HasSum (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      q₁ ^ x.1.1 • (q₂ ^ x.2.1 •
        ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) -
          (q₂ - 1) • a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1)) -
        (q₁ - 1) • (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) -
          (q₂ - 1) • a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))))) T) :
    T = S := by
  let b : ℕ → E := fun p ↦ ∑' r : ℕ, a p (r + 1)
  have hb_row : ∀ p : ℕ, 1 ≤ p → HasSum (fun r : ℕ ↦ a p (r + 1)) (b p) := fun p hp ↦ by
    simpa [b, Nat.sub_add_cancel hp] using (ha.summable.prod_factor (p - 1)).hasSum
  have hb_sum : HasSum (fun p : ℕ ↦ b (p + 1)) S :=
    ha.prod_fiberwise fun p ↦ (ha.summable.prod_factor p).hasSum
  have hT_slice : ∀ jn : ℕ × ℕ, HasSum (fun km : ℕ × ℕ ↦
      q₁ ^ jn.1 • (q₂ ^ km.1 •
        ((a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) -
          (q₂ - 1) • a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1)) -
        (q₁ - 1) • (a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) -
          (q₂ - 1) • a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1)))))
      (q₁ ^ jn.1 • (b ((2 * jn.2 + 1) * 2 ^ jn.1) -
        (q₁ - 1) • b ((2 * jn.2 + 2) * 2 ^ jn.1))) := by
    intro ⟨j, n⟩
    by_cases hq1 : q₁ ^ j = 0
    · simp only [hq1, zero_smul]; exact hasSum_zero
    · let c : ℕ → E := fun r ↦ a ((2 * n + 1) * 2 ^ j) r - (q₁ - 1) • a ((2 * n + 2) * 2 ^ j) r
      have hc_sum : HasSum (fun r : ℕ ↦ c (r + 1))
          (b ((2 * n + 1) * 2 ^ j) - (q₁ - 1) • b ((2 * n + 2) * 2 ^ j)) :=
        (hb_row _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))).sub
          ((hb_row _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))).const_smul _)
      have hslice := (hT.summable.prod_factor (j, n)).hasSum
      have hslice_div : HasSum (fun km : ℕ × ℕ ↦ q₂ ^ km.1 •
          (c ((2 * km.2 + 1) * 2 ^ km.1) - (q₂ - 1) • c ((2 * km.2 + 2) * 2 ^ km.1)))
          ((q₁ ^ j)⁻¹ • ∑' km : ℕ × ℕ, q₁ ^ j • (q₂ ^ km.1 •
            ((a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) -
              (q₂ - 1) • a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1)) -
            (q₁ - 1) • (a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) -
              (q₂ - 1) • a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1))))) := by
        refine (hslice.const_smul (q₁ ^ j)⁻¹).congr_fun fun km ↦ ?_
        dsimp only [c, Function.comp_def]
        rw [smul_smul, inv_mul_cancel₀ hq1, one_smul]
        simp only [smul_sub, smul_smul, mul_comm (q₂ ^ km.1) (q₁ - 1),
          mul_comm (q₂ - 1) (q₁ - 1)]
        abel
      have heq_slice := congrArg (q₁ ^ j • ·) (hasSum_qMultisection_baseTwo q₂ c hc_sum hslice_div)
      rw [smul_smul, mul_inv_cancel₀ hq1, one_smul] at heq_slice
      rwa [heq_slice] at hslice
  exact hasSum_qMultisection_baseTwo q₁ b hb_sum (hT.prod_fiberwise hT_slice)

private lemma hasProd_doubleMultisection_baseTwo_of_factor {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (q₁ q₂ : ℤ) (a : ℕ → ℕ → G)
    {P Q : G}
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (hQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1)) Q)
    (hrow : ∀ p : ℕ, Multipliable fun r : ℕ ↦ a (p + 1) (r + 1))
    (hcol : ∀ jn : ℕ × ℕ, Multipliable fun km : ℕ × ℕ ↦
      ((a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) /
      (a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ jn.1 * q₂ ^ km.1)) :
    Q = P := by
  let b : ℕ → G := fun p ↦ ∏' r : ℕ, a p (r + 1)
  have hb_row : ∀ p : ℕ, 1 ≤ p → HasProd (fun r : ℕ ↦ a p (r + 1)) (b p) := fun p hp ↦ by
    simpa [b, Nat.sub_add_cancel hp] using (hrow (p - 1)).hasProd
  have hb_prod : HasProd (fun p : ℕ ↦ b (p + 1)) P :=
    ha.prod_fiberwise fun p ↦ (hrow p).hasProd
  have hQ_slice : ∀ jn : ℕ × ℕ, HasProd (fun km : ℕ × ℕ ↦
      ((a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * jn.2 + 1) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) /
      (a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * jn.2 + 2) * 2 ^ jn.1) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ jn.1 * q₂ ^ km.1))
      ((b ((2 * jn.2 + 1) * 2 ^ jn.1) / b ((2 * jn.2 + 2) * 2 ^ jn.1) ^ (q₁ - 1)) ^
        (q₁ ^ jn.1)) := by
    intro ⟨j, n⟩
    let c : ℕ → G := fun r ↦ a ((2 * n + 1) * 2 ^ j) r / a ((2 * n + 2) * 2 ^ j) r ^ (q₁ - 1)
    let B : G := b ((2 * n + 1) * 2 ^ j) / b ((2 * n + 2) * 2 ^ j) ^ (q₁ - 1)
    have hc_prod : HasProd (fun r : ℕ ↦ c (r + 1)) B :=
      (hb_row _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))).div
        ((hb_row _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))).map
          (zpowGroupHom (q₁ - 1)) (continuous_zpow (q₁ - 1)))
    have hslice := (hcol (j, n)).hasProd
    set Qjn := ∏' km : ℕ × ℕ,
      ((a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) /
      (a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) /
        a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ j * q₂ ^ km.1)
    have hterm_eq : ∀ km : ℕ × ℕ,
        ((a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) /
          a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) /
        (a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) /
          a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^
            (q₁ - 1)) ^ (q₁ ^ j * q₂ ^ km.1) =
        ((c ((2 * km.2 + 1) * 2 ^ km.1) /
          c ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^ (q₂ ^ km.1)) ^ (q₁ ^ j) := by
      intro km
      dsimp only [c]
      rw [← zpow_mul, mul_comm (q₂ ^ km.1) (q₁ ^ j)]
      congr 1
      simp only [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_mul, mul_comm (q₂ - 1) (q₁ - 1),
        mul_inv_rev, inv_inv]
      let A := a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1)
      let B := (a ((2 * n + 1) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1))⁻¹
      let C := a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 2) * 2 ^ km.1) ^ ((q₁ - 1) * (q₂ - 1))
      let D := (a ((2 * n + 2) * 2 ^ j) ((2 * km.2 + 1) * 2 ^ km.1) ^ (q₁ - 1))⁻¹
      change A * B * (C * D) = A * D * (C * B)
      rw [mul_assoc A B, mul_comm C D, mul_left_comm B D C, ← mul_assoc A D, mul_comm B C]
    have hB_block := (hasProd_Icc_tendsto_of_hasProd (by omega : 2 ≤ 2) hc_prod).zpow (q₁ ^ j)
    have hQ_block : Tendsto (fun K : ℕ ↦ ∏ km ∈ qBlockFinset 2 K,
        ((c ((2 * km.2 + 1) * 2 ^ km.1) /
          c ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^ (q₂ ^ km.1)) ^ (q₁ ^ j))
        atTop (𝓝 Qjn) :=
      (hslice.comp (tendsto_qBlockFinset_atTop (by omega))).congr fun K ↦
        Finset.prod_congr rfl fun km _ ↦ hterm_eq km
    have hX_lim : Tendsto (fun K : ℕ ↦ (c (2 ^ K) ^ (q₂ ^ K)) ^ (q₁ ^ j))
        atTop (𝓝 (B ^ (q₁ ^ j) / Qjn)) := by
      refine (hB_block.div' hQ_block).congr fun K ↦ ?_
      rw [Finset.prod_zpow (fun km ↦ (c ((2 * km.2 + 1) * 2 ^ km.1) /
        c ((2 * km.2 + 2) * 2 ^ km.1) ^ (q₂ - 1)) ^ (q₂ ^ km.1)) (qBlockFinset 2 K) (q₁ ^ j),
        prod_qBlockFinset_zpow_baseTwo K q₂ c, div_zpow, div_div_eq_mul_div, mul_div_cancel_left]
    have hcof : Tendsto (fun K : ℕ ↦ (K, (0 : ℕ))) atTop cofinite :=
      Nat.cofinite_eq_atTop ▸
        Function.Injective.tendsto_cofinite fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hterm : Tendsto (fun K : ℕ ↦
        ((c (2 ^ K) / c (2 ^ (K + 1)) ^ (q₂ - 1)) ^ (q₂ ^ K)) ^ (q₁ ^ j)) atTop (𝓝 1) :=
      (hslice.multipliable.tendsto_cofinite_one.comp hcof).congr fun K ↦ by
        simpa [Function.comp_def, pow_succ'] using hterm_eq (K, 0)
    have hQjn_eq : Qjn = B ^ (q₁ ^ j) :=
      (div_eq_one.mp (baseTwo_qLim_eq_one q₂ (q₁ ^ j) c (B ^ (q₁ ^ j) / Qjn) hX_lim hterm)).symm
    rwa [hQjn_eq] at hslice
  exact hasProd_qMultisection_baseTwo_int q₁ b hb_prod (hQ.prod_fiberwise hQ_slice)

/-- Double-indexed 2D base-$2$ multiplicative $q$-multisection in a complete Hausdorff commutative
topological group for integer parameters `q₁, q₂ : ℤ`. -/
theorem hasProd_doubleMultisection_baseTwo {G : Type*} [CommGroup G] [UniformSpace G]
    [IsUniformGroup G] [CompleteSpace G] [T2Space G] (q₁ q₂ : ℤ) (a : ℕ → ℕ → G) {P Q : G}
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (hQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1)) Q) :
    Q = P :=
  hasProd_doubleMultisection_baseTwo_of_factor q₁ q₂ a ha hQ
    (fun p ↦ ha.multipliable.prod_factor p) (fun jn ↦ hQ.multipliable.prod_factor jn)

private lemma multipliable_units_prod_factor {K : Type*} [NormedField K] [CompleteSpace K]
    {β γ : Type*} {f : β × γ → Kˣ} (hf : Multipliable f) (b : β) :
    Multipliable fun c : γ ↦ f (b, c) := by
  classical
  obtain ⟨s, hs⟩ := hf.vanishing (Units.continuous_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (1 : K) (by norm_num : (0 : ℝ) < 1 / 2)))
  let s₀ : Finset γ := (s.filter (·.1 = b)).image Prod.snd
  have hs₀ : ∀ t : Finset γ, Disjoint t s₀ →
      ‖(∏ c ∈ t, (f (b, c) : K)) - 1‖ < 1 / 2 := fun t ht ↦ by
    let t' := t.map ⟨fun c ↦ (b, c), Prod.mk_right_injective b⟩
    have hdisj : Disjoint t' s := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_map.mp hx1 with ⟨c, hc, rfl⟩
      exact Finset.disjoint_left.mp ht hc (Finset.mem_image.mpr ⟨(b, c),
        Finset.mem_filter.mpr ⟨hx2, rfl⟩, rfl⟩)
    simpa [t', ← Units.coeHom_apply, map_prod, Metric.mem_ball, dist_eq_norm] using hs t' hdisj
  let P₀ : K := ∏ c ∈ s₀, (f (b, c) : K)
  have hP₀_ne : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦ Units.ne_zero (f (b, c))
  have hcauchy : CauchySeq fun t : Finset γ ↦ ∏ c ∈ t, (f (b, c) : K) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (3 * ‖P₀‖ + 1))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    obtain ⟨s₁, hs₁⟩ := hf.vanishing (Units.continuous_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (1 : K) hδ))
    let u := s₀ ∪ (s₁.filter (·.1 = b)).image Prod.snd
    refine ⟨u, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hdiff_sub : ∀ {t : Finset γ}, u ⊆ t →
        dist (∏ c ∈ t, (f (b, c) : K)) (∏ c ∈ u, (f (b, c) : K)) < ε / 2 := fun {t} ht ↦ by
      let t' := (t \ u).map ⟨fun c ↦ (b, c), Prod.mk_right_injective b⟩
      have hu_bound : ‖(∏ c ∈ t \ u, (f (b, c) : K)) - 1‖ < δ := by
        have hdisj : Disjoint t' s₁ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases Finset.mem_map.mp hx1 with ⟨c, hc, rfl⟩
          exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(b, c), Finset.mem_filter.mpr ⟨hx2, rfl⟩, rfl⟩))
        simpa only [t', Set.mem_preimage, Metric.mem_ball, dist_eq_norm, units_val_prod,
          Finset.prod_map, Function.Embedding.coeFn_mk] using hs₁ t' hdisj
      have hPu_norm : ‖∏ c ∈ u, (f (b, c) : K)‖ ≤ (3 / 2 : ℝ) * ‖P₀‖ := by
        rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := s₀)), norm_mul]
        have hlt := hs₀ (u \ s₀) Finset.sdiff_disjoint
        have hle : ‖∏ c ∈ u \ s₀, (f (b, c) : K)‖ ≤ 3 / 2 := by
          have h1 := norm_sub_norm_le (∏ c ∈ u \ s₀, (f (b, c) : K)) (1 : K)
          simp only [norm_one] at h1
          linarith
        nlinarith [norm_nonneg P₀]
      rw [dist_eq_norm, ← Finset.prod_sdiff ht, mul_comm (∏ c ∈ t \ u, _), ← mul_sub_one, norm_mul]
      calc
        ‖∏ c ∈ u, (f (b, c) : K)‖ * ‖(∏ c ∈ t \ u, (f (b, c) : K)) - 1‖
            ≤ (3 / 2 : ℝ) * ‖P₀‖ * δ :=
              mul_le_mul hPu_norm hu_bound.le (norm_nonneg _) (by positivity)
        _ ≤ (3 / 2 : ℝ) * ‖P₀‖ * (ε / (3 * ‖P₀‖ + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (3 * ‖P₀‖ / (3 * ‖P₀‖ + 1)) * (ε / 2) := by ring
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
            (by rw [div_lt_one (by positivity)]; linarith [norm_nonneg P₀]) (by positivity)
        _ = ε / 2 := one_mul _
    exact (dist_triangle_right _ _ _).trans_lt
      (add_halves ε ▸ add_lt_add (hdiff_sub ht₁) (hdiff_sub ht₂))
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hQ_ne : Q ≠ 0 := by
    have hlow : ∀ᶠ t in (atTop : Filter (Finset γ)),
        (1 / 2 : ℝ) * ‖P₀‖ ≤ ‖∏ c ∈ t, (f (b, c) : K)‖ :=
      eventually_atTop.mpr ⟨s₀, fun t ht ↦ by
        rw [← Finset.prod_sdiff ht, norm_mul]
        have hlt := hs₀ (t \ s₀) Finset.sdiff_disjoint
        have hge : 1 / 2 ≤ ‖∏ c ∈ t \ s₀, (f (b, c) : K)‖ := by
          have h1 := norm_sub_norm_le (1 : K) (∏ c ∈ t \ s₀, (f (b, c) : K))
          simp only [norm_one] at h1
          rw [norm_sub_rev] at h1
          linarith
        nlinarith [norm_nonneg P₀]⟩
    have hP₀_pos : 0 < (1 / 2 : ℝ) * ‖P₀‖ :=
      mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (norm_pos_iff.mpr hP₀_ne)
    exact norm_pos_iff.mp (lt_of_lt_of_le hP₀_pos (ge_of_tendsto hQ.norm hlow))
  exact ⟨Units.mk0 Q hQ_ne, hasProd_units_iff.mpr hQ⟩

/-- Double-indexed 2D base-$2$ multiplicative $q$-multisection in a complete normed field (e.g.
`ℂ`) for integer parameters `q₁, q₂ : ℤ`, under `a p r ≠ 0`, `P ≠ 0`, and `Q ≠ 0`. -/
theorem hasProd_doubleMultisection_baseTwo₀ {K : Type*} [NormedField K] [CompleteSpace K]
    (q₁ q₂ : ℤ) (a : ℕ → ℕ → K) (ha0 : ∀ p r, 1 ≤ p → 1 ≤ r → a p r ≠ 0) {P Q : K}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (haQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1)) Q) :
    Q = P := by
  let aU : ℕ → ℕ → Kˣ := fun p r ↦
    if hp : 1 ≤ p then if hr : 1 ≤ r then Units.mk0 (a p r) (ha0 p r hp hr) else 1 else 1
  have haU : ∀ p r, 1 ≤ p → 1 ≤ r → (aU p r : K) = a p r := fun p r hp hr ↦ by simp [aU, hp, hr]
  have hPU : HasProd (fun p : ℕ × ℕ ↦ aU (p.1 + 1) (p.2 + 1)) (Units.mk0 P hP) :=
    hasProd_units_iff.mpr (by simpa [aU] using ha)
  have hQU : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((aU ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        aU ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (aU ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        aU ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1)) (Units.mk0 Q hQ) := by
    rw [hasProd_units_iff]
    refine haQ.congr_fun fun x ↦ ?_
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val]
    have hpos : ∀ c d : ℕ, 1 ≤ (c + 1) * 2 ^ d := fun c d ↦ Nat.mul_pos (Nat.succ_pos _)
      (Nat.pow_pos (by omega))
    rw [haU _ _ (hpos _ _) (hpos _ _), haU _ _ (hpos _ _) (hpos _ _),
      haU _ _ (hpos _ _) (hpos _ _), haU _ _ (hpos _ _) (hpos _ _)]
  exact congrArg Units.val (hasProd_doubleMultisection_baseTwo_of_factor q₁ q₂ aU hPU hQU
    (fun p ↦ multipliable_units_prod_factor hPU.multipliable p)
    (fun jn ↦ multipliable_units_prod_factor hQU.multipliable jn))

/-- Double-indexed 2D base-$2$ positive-real multiplicative $q$-multisection for real
parameters `q₁, q₂ : ℝ`, under `0 < a p r`, `0 < P`, and `0 < Q`. -/
theorem hasProd_doubleMultisection_baseTwo_posReal (q₁ q₂ : ℝ) (a : ℕ → ℕ → ℝ)
    (ha0 : ∀ p r, 1 ≤ p → 1 ≤ r → 0 < a p r) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (ha : HasProd (fun p : ℕ × ℕ ↦ a (p.1 + 1) (p.2 + 1)) P)
    (haQ : HasProd (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1)) Q) :
    Q = P := by
  have hpos : ∀ c d : ℕ, 1 ≤ (c + 1) * 2 ^ d :=
    fun c d ↦ Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (by omega))
  have hS := hasSum_log_of_hasProd_pos (fun p ↦ ha0 _ _ (Nat.succ_pos _) (Nat.succ_pos _)) hP ha
  have hpos_x : ∀ x : (ℕ × ℕ) × (ℕ × ℕ),
      0 < ((a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) /
      (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1) /
        a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1) ^ (q₂ - 1)) ^
          (q₁ - 1)) ^ (q₁ ^ x.1.1 * q₂ ^ x.2.1) := fun x ↦
    Real.rpow_pos_of_pos (div_pos
      (div_pos (ha0 _ _ (hpos _ _) (hpos _ _))
        (Real.rpow_pos_of_pos (ha0 _ _ (hpos _ _) (hpos _ _)) _))
      (Real.rpow_pos_of_pos (div_pos (ha0 _ _ (hpos _ _) (hpos _ _))
        (Real.rpow_pos_of_pos (ha0 _ _ (hpos _ _) (hpos _ _)) _)) _)) _
  have hT : HasSum (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      q₁ ^ x.1.1 * (q₂ ^ x.2.1 *
        ((Real.log (a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1)) -
          (q₂ - 1) * Real.log (a ((2 * x.1.2 + 1) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))) -
        (q₁ - 1) * (Real.log (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 1) * 2 ^ x.2.1)) -
          (q₂ - 1) *
            Real.log (a ((2 * x.1.2 + 2) * 2 ^ x.1.1) ((2 * x.2.2 + 2) * 2 ^ x.2.1))))))
      (Real.log Q) := by
    refine (hasSum_log_of_hasProd_pos hpos_x hQ haQ).congr_fun fun x ↦ ?_
    have a13 := ha0 _ _ (hpos (2 * x.1.2) x.1.1) (hpos (2 * x.2.2) x.2.1)
    have a14 := ha0 _ _ (hpos (2 * x.1.2) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)
    have a23 := ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2) x.2.1)
    have a24 := ha0 _ _ (hpos (2 * x.1.2 + 1) x.1.1) (hpos (2 * x.2.2 + 1) x.2.1)
    have hd1 := div_pos a13 (Real.rpow_pos_of_pos a14 (q₂ - 1))
    have hd2 := div_pos a23 (Real.rpow_pos_of_pos a24 (q₂ - 1))
    rw [Real.log_rpow (div_pos hd1 (Real.rpow_pos_of_pos hd2 _)),
      Real.log_div hd1.ne' (Real.rpow_pos_of_pos hd2 _).ne',
      Real.log_div a13.ne' (Real.rpow_pos_of_pos a14 _).ne', Real.log_rpow a14,
      Real.log_rpow hd2, Real.log_div a23.ne' (Real.rpow_pos_of_pos a24 _).ne',
      Real.log_rpow a24]
    ring
  exact Real.log_injOn_pos hQ hP
    (hasSum_doubleMultisection_baseTwo q₁ q₂ (fun p r ↦ Real.log (a p r)) hS hT)

end TruncatedAndDouble

end Papers.arxiv_2305_17585
