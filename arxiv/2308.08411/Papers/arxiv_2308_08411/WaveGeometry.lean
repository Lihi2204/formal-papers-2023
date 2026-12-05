module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08411.LatticeBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric and Analytic Lemmas for Wave Equation Lattice Counting

Geometric volume-packing, 1D fiber derivative, and triangle-altitude estimates used in the
proof of Lemma 3.1 (`\label{counting:wave}`) of Yu Deng, Andrea R. Nahmod, and Haitian Yue,
*The Probabilistic Scaling Paradigm*, `arXiv:2308.08411`.

## Main declarations

* `Papers.«arxiv-2308.08411».japaneseBracket_sub_norm_le_one`
* `Papers.«arxiv-2308.08411».waveDiffCount_le_normDiff`
* `Papers.«arxiv-2308.08411».waveSumCount_le_normSum`
* `Papers.«arxiv-2308.08411».card_lattice_cylinder_le`
* `Papers.«arxiv-2308.08411».card_waveSum_fiber_le`
* `Papers.«arxiv-2308.08411».card_waveDiff_fiber_le`
* `Papers.«arxiv-2308.08411».waveSum_perp_le`
* `Papers.«arxiv-2308.08411».waveSum_grad_ge`
* `Papers.«arxiv-2308.08411».waveSum_grad_small_a`
* `Papers.«arxiv-2308.08411».waveDiff_perp_le`
* `Papers.«arxiv-2308.08411».waveDiff_grad_eq`
* `Papers.«arxiv-2308.08411».exists_coord_ge_norm_div_sqrt`
-/

public section

namespace Papers.arxiv_2308_08411

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Japanese Bracket Comparison and Phase Reductions -/

/-- For any lattice vector $v \in \mathbb{Z}^d$, $0 \le \langle v \rangle - |v| \le 1$. -/
theorem japaneseBracket_sub_norm_le_one {d : ℕ} (v : Fin d → ℤ) :
    0 ≤ japaneseBracket v - ‖toEuclid v‖ ∧ japaneseBracket v - ‖toEuclid v‖ ≤ 1 := by
  rw [japaneseBracket_def]
  set r : ℝ := ‖toEuclid v‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1 : r ≤ Real.sqrt (1 + r ^ 2) := by rw [Real.le_sqrt hr (by positivity)]; linarith
  have h2 : Real.sqrt (1 + r ^ 2) ≤ r + 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  exact ⟨sub_nonneg.mpr h1, sub_le_iff_le_add'.mpr h2⟩

/-- Reducing the wave difference count with Japanese brackets to Euclidean norms up to error $2$. -/
theorem waveDiffCount_le_normDiff (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) :
    waveDiffCount d N a m ≤ ((dyadicShell d N).filter fun n ↦
      |‖toEuclid (a + n)‖ - ‖toEuclid n‖ - (m : ℝ)| ≤ 2).card := by
  classical
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter] at hn ⊢
  obtain ⟨h0an, h1an⟩ := japaneseBracket_sub_norm_le_one (a + n)
  obtain ⟨h0n, h1n⟩ := japaneseBracket_sub_norm_le_one n
  rw [abs_le] at hn ⊢
  exact ⟨hn.1, by constructor <;> linarith⟩

/-- Reducing the wave sum count with Japanese brackets to Euclidean norms up to error $3$. -/
theorem waveSumCount_le_normSum (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) :
    waveSumCount d N a m ≤ ((dyadicShell d N).filter fun n ↦
      |‖toEuclid (a + n)‖ + ‖toEuclid n‖ - (m : ℝ)| ≤ 3).card := by
  classical
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter] at hn ⊢
  obtain ⟨h0an, h1an⟩ := japaneseBracket_sub_norm_le_one (a + n)
  obtain ⟨h0n, h1n⟩ := japaneseBracket_sub_norm_le_one n
  rw [abs_le] at hn ⊢
  exact ⟨hn.1, by constructor <;> linarith⟩

/-! ### 2. Lattice Cylinder Volume-Packing Bound -/

private lemma card_latticeCube_ceil_le {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 1 ≤ X) :
    ((latticeCube k (Nat.ceil X)).card : ℝ) ≤ (4 + 2 * (k : ℝ)) ^ k * X ^ k := by
  rw [card_latticeCube]
  have hceil : (Nat.ceil X : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : ((2 * Nat.ceil X + 1 : ℕ) : ℝ) ≤ (4 + 2 * (k : ℝ)) * X := by
    push_cast; nlinarith
  have hcast : (((2 * Nat.ceil X + 1) ^ k : ℕ) : ℝ) =
      ((2 * Nat.ceil X + 1 : ℕ) : ℝ) ^ k := by push_cast; rfl
  rw [hcast, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase k

private lemma volume_unitBox {k : ℕ} (n : Fin k → ℤ) :
    volume {y : EuclideanSpace ℝ (Fin k) |
      ∀ i, (n i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < (n i : ℝ) + 1} = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let B : Set (Fin k → ℝ) := Set.univ.pi fun i ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : e ⁻¹' B = {y : EuclideanSpace ℝ (Fin k) |
      ∀ i, (n i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < (n i : ℝ) + 1} := by
    ext y; simp [B, e, MeasurableEquiv.toLp_symm_apply]
  rw [← hpre, hmp.measure_preimage hB_meas.nullMeasurableSet, Real.volume_pi_Ico]
  simp

private lemma volume_cylBox {k : ℕ} (i₀ : Fin k) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {z : EuclideanSpace ℝ (Fin k) |
      |z.ofLp i₀| ≤ A ∧ ∀ j ≠ i₀, |z.ofLp j| ≤ B} =
      ENNReal.ofReal ((2 * A) * (2 * B) ^ (k - 1)) := by
  classical
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let lo : Fin k → ℝ := fun j ↦ if j = i₀ then -A else -B
  let hi : Fin k → ℝ := fun j ↦ if j = i₀ then A else B
  let R : Set (Fin k → ℝ) := Set.univ.pi fun j ↦ Set.Icc (lo j) (hi j)
  have hpre : e ⁻¹' R = {z : EuclideanSpace ℝ (Fin k) |
      |z.ofLp i₀| ≤ A ∧ ∀ j ≠ i₀, |z.ofLp j| ≤ B} := by
    ext z
    simp only [Set.mem_preimage, R, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_ofPred_eq, e, MeasurableEquiv.toLp_symm_apply]
    refine ⟨fun hz ↦ ⟨abs_le.mpr (by simpa [lo, hi] using hz i₀), fun j hj ↦
      abs_le.mpr (by simpa [lo, hi, hj] using hz j)⟩, fun ⟨h0, hj⟩ j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst hji; simp [lo, hi, abs_le.mp h0]
    · simp [lo, hi, hji, abs_le.mp (hj j hji)]
  have hR_meas : MeasurableSet R := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, hmp.measure_preimage hR_meas.nullMeasurableSet, volume_pi_pi]
  have hvol : ∀ j : Fin k, volume (Set.Icc (lo j) (hi j)) =
      ENNReal.ofReal (if j = i₀ then 2 * A else 2 * B) := fun j ↦ by
    rw [Real.volume_Icc]
    by_cases hji : j = i₀
    · subst hji; simp only [lo, hi, ↓reduceIte]; congr 1; ring
    · simp only [lo, hi, hji, ↓reduceIte]; congr 1; ring
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ if j = i₀ then 2 * A else 2 * B := fun j _ ↦ by
    by_cases hji : j = i₀
    · simp only [hji, ↓reduceIte]; linarith
    · simp only [hji, ↓reduceIte]; linarith
  simp_rw [hvol]
  rw [← ENNReal.ofReal_prod_of_nonneg hnonneg]
  congr 1
  have hcard : (Finset.univ.filter fun x : Fin k ↦ x ≠ i₀).card = k - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ.filter fun x : Fin k ↦ x = i₀) = {i₀} :=
    (Finset.filter_eq' Finset.univ i₀).trans
      (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i₀)))
  have hf2 : (Finset.univ.filter fun x : Fin k ↦ ¬x = i₀) =
      Finset.univ.filter fun x : Fin k ↦ x ≠ i₀ := rfl
  rw [hf1, hf2, Finset.prod_singleton, Finset.prod_const, hcard]

private lemma norm_sub_toEuclid_le {k : ℕ} {n : Fin k → ℤ} {y : EuclideanSpace ℝ (Fin k)}
    (hy : ∀ i, (n i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < (n i : ℝ) + 1) :
    ‖y - toEuclid n‖ ≤ (k : ℝ) := by
  have hsq : ‖y - toEuclid n‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin k, ‖(y - toEuclid n).ofLp i‖ ^ 2 ≤ 1 := fun i ↦ by
      have h1 : 0 ≤ y.ofLp i - (n i : ℝ) := sub_nonneg.mpr (hy i).1
      have h2 : y.ofLp i - (n i : ℝ) ≤ 1 := by linarith [(hy i).2]
      rw [PiLp.sub_apply, toEuclid_apply, Real.norm_eq_abs, sq_abs]; nlinarith
    calc ∑ i : Fin k, ‖(y - toEuclid n).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (k : ℝ) := by simp
      _ ≤ (k : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg k)] at hsqrt

/-- Lattice cylinder volume-packing bound: the number of lattice points $n \in \mathbb{Z}^k$ with
$|n| \le L$ lying within distance $R$ of the line $\mathbb{R} w$ is at most
$(4 + 2k)^k L \min(L, R)^{k-1}$. -/
theorem card_lattice_cylinder_le {k : ℕ} (hk : 1 ≤ k) (w : EuclideanSpace ℝ (Fin k))
    {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R)
    [DecidablePred fun n : Fin k → ℤ ↦ ‖toEuclid n‖ ≤ L ∧ ∃ t : ℝ, ‖toEuclid n - t • w‖ ≤ R] :
    (((latticeCube k (Nat.ceil L)).filter fun n ↦
        ‖toEuclid n‖ ≤ L ∧ ∃ t : ℝ, ‖toEuclid n - t • w‖ ≤ R).card : ℝ) ≤
      (4 + 2 * (k : ℝ)) ^ k * L * (min L R) ^ (k - 1) := by
  classical
  let S : Finset (Fin k → ℤ) := (latticeCube k (Nat.ceil L)).filter fun n ↦
    ‖toEuclid n‖ ≤ L ∧ ∃ t : ℝ, ‖toEuclid n - t • w‖ ≤ R
  change (S.card : ℝ) ≤ (4 + 2 * (k : ℝ)) ^ k * L * (min L R) ^ (k - 1)
  have hL_pow : L * L ^ (k - 1) = L ^ k := by
    calc L * L ^ (k - 1) = L ^ 1 * L ^ (k - 1) := by rw [pow_one]
      _ = L ^ (1 + (k - 1)) := (pow_add L 1 (k - 1)).symm
      _ = L ^ k := by congr 1; omega
  by_cases hLR : L ≤ R
  · rw [min_eq_left hLR]
    have hsub : S ⊆ latticeCube k (Nat.ceil L) := Finset.filter_subset _ _
    have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_latticeCube_ceil_le hk hL)
    calc (S.card : ℝ) ≤ (4 + 2 * (k : ℝ)) ^ k * L ^ k := h1
      _ = (4 + 2 * (k : ℝ)) ^ k * L * L ^ (k - 1) := by rw [← hL_pow]; ring
  · push Not at hLR
    rw [min_eq_right hLR.le]
    by_cases hw : w = 0
    · subst hw
      have hsub : S ⊆ latticeCube k (Nat.ceil R) := by
        intro n hn
        simp only [S, Finset.mem_filter] at hn
        rcases hn.2 with ⟨_, t, ht⟩
        rw [smul_zero, sub_zero] at ht
        simp only [latticeCube_def, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi : |(n i : ℝ)| ≤ ‖toEuclid n‖ := by
          simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) i
        have hceil : R ≤ (Nat.ceil R : ℤ) := by exact_mod_cast Nat.le_ceil R
        have habs := abs_le.mp (hi.trans (ht.trans hceil))
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      have h1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_latticeCube_ceil_le hk hR)
      have hRk : R ^ k = R * R ^ (k - 1) := by
        calc R ^ k = R ^ (1 + (k - 1)) := by congr 1; omega
          _ = R * R ^ (k - 1) := by rw [pow_add, pow_one]
      have hR_le : R ≤ L := hLR.le
      calc (S.card : ℝ) ≤ (4 + 2 * (k : ℝ)) ^ k * R ^ k := h1
        _ = (4 + 2 * (k : ℝ)) ^ k * R * R ^ (k - 1) := by rw [hRk]; ring
        _ ≤ (4 + 2 * (k : ℝ)) ^ k * L * R ^ (k - 1) := by gcongr
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let e : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
      let i₀ : Fin k := ⟨0, hk⟩
      let s0 : Set (Fin k) := {i₀}
      let v0 : Fin k → EuclideanSpace ℝ (Fin k) := fun _ ↦ e
      have hv0_orth : Orthonormal ℝ (s0.domRestrict v0) := by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        have hi' : i = i₀ := by simpa [s0] using hi
        have hj' : j = i₀ := by simpa [s0] using hj
        have hij : (⟨i, hi⟩ : s0) = ⟨j, hj⟩ := Subtype.ext (hi'.trans hj'.symm)
        simp [hij, Set.domRestrict, v0, he_norm]
      obtain ⟨b, hb⟩ :=
        Orthonormal.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace hv0_orth
      have hb0 : b i₀ = e := hb i₀ (Set.mem_singleton i₀)
      let U : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := b.repr
      have hUw : ∀ j : Fin k, j ≠ i₀ → (U w).ofLp j = 0 := by
        intro j hj
        have hw_eq : w = ‖w‖ • b i₀ := by
          rw [hb0, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        rw [hw_eq, map_smul, b.repr_self, PiLp.smul_apply, PiLp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), smul_zero]
      let Q : (Fin k → ℤ) → Set (EuclideanSpace ℝ (Fin k)) := fun n ↦
        {y | ∀ i, (n i : ℝ) ≤ y.ofLp i ∧ y.ofLp i < (n i : ℝ) + 1}
      have hQ_disj : Set.PairwiseDisjoint (↑S : Set (Fin k → ℤ)) Q := by
        intro n₁ _ n₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro y hy₁ hy₂
        apply hne
        ext i
        exact le_antisymm
          (Int.lt_add_one_iff.mp (by exact_mod_cast (hy₁ i).1.trans_lt (hy₂ i).2))
          (Int.lt_add_one_iff.mp (by exact_mod_cast (hy₂ i).1.trans_lt (hy₁ i).2))
      have hQ_meas : ∀ n ∈ S, MeasurableSet (Q n) := fun n _ ↦ by
        let eLp := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
        have hpre : Q n = eLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)) := by
          ext y; simp [Q, eLp, MeasurableEquiv.toLp_symm_apply]
        rw [hpre]
        exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage eLp.measurable
      let Box : Set (EuclideanSpace ℝ (Fin k)) :=
        {z | |z.ofLp i₀| ≤ L + (k : ℝ) ∧ ∀ j ≠ i₀, |z.ofLp j| ≤ R + (k : ℝ)}
      have hsub_box : U '' (⋃ n ∈ S, Q n) ⊆ Box := by
        rintro z ⟨y, hy, rfl⟩
        simp only [Set.mem_iUnion, exists_prop] at hy
        obtain ⟨n, hnS, hyQ⟩ := hy
        simp only [S, Finset.mem_filter] at hnS
        obtain ⟨_, hnL, t, hnR⟩ := hnS
        have hy_dist := norm_sub_toEuclid_le hyQ
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hcomp : |(U y).ofLp i₀| ≤ ‖U y‖ := by simpa using PiLp.norm_apply_le (U y) i₀
          rw [U.norm_map] at hcomp
          calc |(U y).ofLp i₀| ≤ ‖y‖ := hcomp
            _ = ‖(y - toEuclid n) + toEuclid n‖ := by rw [sub_add_cancel]
            _ ≤ ‖y - toEuclid n‖ + ‖toEuclid n‖ := norm_add_le _ _
            _ ≤ L + (k : ℝ) := by linarith
        · have hUtw : (U (t • w)).ofLp j = 0 := by
            rw [map_smul, PiLp.smul_apply, hUw j hj, smul_zero]
          have hcomp : |(U y).ofLp j| ≤ ‖U (y - t • w)‖ := by
            have h1 : |(U (y - t • w)).ofLp j| ≤ ‖U (y - t • w)‖ := by
              simpa using PiLp.norm_apply_le (U (y - t • w)) j
            have h2 : (U (y - t • w)).ofLp j = (U y).ofLp j := by
              rw [map_sub, PiLp.sub_apply, hUtw, sub_zero]
            rwa [h2] at h1
          rw [U.norm_map] at hcomp
          calc |(U y).ofLp j| ≤ ‖y - t • w‖ := hcomp
            _ = ‖(y - toEuclid n) + (toEuclid n - t • w)‖ := by rw [sub_add_sub_cancel]
            _ ≤ ‖y - toEuclid n‖ + ‖toEuclid n - t • w‖ := norm_add_le _ _
            _ ≤ R + (k : ℝ) := by linarith
      have hvol_union : volume (⋃ n ∈ S, Q n) = (S.card : ℝ≥0∞) := by
        rw [measure_biUnion_finset hQ_disj hQ_meas]
        simp [Q, volume_unitBox]
      have hvol_img : volume (U '' (⋃ n ∈ S, Q n)) = (S.card : ℝ≥0∞) := by
        rw [← U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding,
          U.injective.preimage_image _, hvol_union]
      have hvol_le : (S.card : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 * (L + (k : ℝ))) * (2 * (R + (k : ℝ))) ^ (k - 1)) := by
        rw [← hvol_img,
          ← volume_cylBox i₀ (L + (k : ℝ)) (R + (k : ℝ)) (by positivity) (by positivity)]
        exact measure_mono hsub_box
      have hvol_real : (S.card : ℝ) ≤
          (2 * (L + (k : ℝ))) * (2 * (R + (k : ℝ))) ^ (k - 1) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hA : 2 * (L + (k : ℝ)) ≤ (4 + 2 * (k : ℝ)) * L := by nlinarith
      have hB : 2 * (R + (k : ℝ)) ≤ (4 + 2 * (k : ℝ)) * R := by nlinarith
      have hk_eq : 1 + (k - 1) = k := by omega
      calc (S.card : ℝ) ≤ (2 * (L + (k : ℝ))) * (2 * (R + (k : ℝ))) ^ (k - 1) := hvol_real
        _ ≤ ((4 + 2 * (k : ℝ)) * L) * ((4 + 2 * (k : ℝ)) * R) ^ (k - 1) := by gcongr
        _ = (4 + 2 * (k : ℝ)) ^ (1 + (k - 1)) * L * R ^ (k - 1) := by
            rw [mul_pow, pow_add, pow_one]; ring
        _ = (4 + 2 * (k : ℝ)) ^ k * L * R ^ (k - 1) := by rw [hk_eq]

/-! ### 3. One-Dimensional Fiber Bounds -/

private lemma sqrt_sq_add_sq_convex_ineq (a b ρ : ℝ) (ha : 0 < Real.sqrt (a ^ 2 + ρ ^ 2)) :
    (a / Real.sqrt (a ^ 2 + ρ ^ 2)) * (b - a) ≤
      Real.sqrt (b ^ 2 + ρ ^ 2) - Real.sqrt (a ^ 2 + ρ ^ 2) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  have hprod : a * b + ρ ^ 2 ≤ Real.sqrt (b ^ 2 + ρ ^ 2) * Real.sqrt (a ^ 2 + ρ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a - b)])
  have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ a ^ 2 + ρ ^ 2)
  nlinarith

private lemma card_finset_Icc_int_bound {S : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (hgap : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → (t₂ : ℝ) - (t₁ : ℝ) ≤ D) :
    (S.card : ℝ) ≤ 1 + D := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hne)
    have hsub : S ⊆ Finset.Icc a b := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hcard : (S.card : ℤ) ≤ b + 1 - a :=
      (Int.ofNat_le.mpr (Finset.card_le_card hsub)).trans_eq
        (Int.card_Icc_of_le (a := a) (b := b) (by omega))
    have hcast : (S.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have h1 : ((S.card : ℤ) : ℝ) ≤ ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hcard
      push_cast at h1; linarith
    linarith [hgap a (Finset.min'_mem S hne) b (Finset.max'_mem S hne) hab]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith

/-- One-dimensional fiber bound for the wave sum phase (via convexity of $\sqrt{t^2 + \rho^2}$). -/
theorem card_waveSum_fiber_le (B : ℕ) (c ρ₀ ρ₁ m η : ℝ) (hη : 0 < η) (pos : Bool)
    [DecidablePred fun t : ℤ ↦
      0 < Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
      0 < Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) + Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 3 ∧
      η ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) +
          (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))] :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
        0 < Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
        0 < Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
        |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) + Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 3 ∧
        η ≤ (if pos then (1 : ℝ) else -1) *
          (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) +
            (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))).card : ℝ) ≤
      1 + 6 / η := by
  classical
  let S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
    0 < Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
    0 < Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
    |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) + Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 3 ∧
    η ≤ (if pos then (1 : ℝ) else -1) *
      (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) +
        (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))
  change (S.card : ℝ) ≤ 1 + 6 / η
  refine card_finset_Icc_int_bound (by positivity) fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
  simp only [S, Finset.mem_filter] at ht₁ ht₂
  rcases ht₁ with ⟨_, hr0₁, hr1₁, hm₁, hd₁⟩
  rcases ht₂ with ⟨_, hr0₂, hr1₂, hm₂, hd₂⟩
  set f : ℝ → ℝ := fun x ↦ Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) + Real.sqrt (x ^ 2 + ρ₀ ^ 2)
  rw [abs_le] at hm₁ hm₂
  have hf_diff : f (t₂ : ℝ) - f (t₁ : ℝ) ≤ 6 := by dsimp [f]; linarith
  have hf_diff' : f (t₁ : ℝ) - f (t₂ : ℝ) ≤ 6 := by dsimp [f]; linarith
  have hconv : ∀ x₁ x₂ : ℝ,
      0 < Real.sqrt (x₁ ^ 2 + ρ₀ ^ 2) → 0 < Real.sqrt ((x₁ + c) ^ 2 + ρ₁ ^ 2) →
      ((x₁ + c) / Real.sqrt ((x₁ + c) ^ 2 + ρ₁ ^ 2) +
        x₁ / Real.sqrt (x₁ ^ 2 + ρ₀ ^ 2)) * (x₂ - x₁) ≤ f x₂ - f x₁ := by
    intro x₁ x₂ hx0 hx1
    have hA := sqrt_sq_add_sq_convex_ineq (x₁ + c) (x₂ + c) ρ₁ hx1
    have hB := sqrt_sq_add_sq_convex_ineq x₁ x₂ ρ₀ hx0
    rw [show (x₂ + c) - (x₁ + c) = x₂ - x₁ by ring] at hA
    dsimp [f]; linarith
  have ht_nonneg : (0 : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht₁₂)
  have hmul : η * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ 6 := by
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hd₂
      exact (by nlinarith [hconv (t₂ : ℝ) (t₁ : ℝ) hr0₂ hr1₂] :
        η * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ f (t₁ : ℝ) - f (t₂ : ℝ)).trans hf_diff'
    · simp only [↓reduceIte, one_mul] at hd₁
      exact (by nlinarith [hconv (t₁ : ℝ) (t₂ : ℝ) hr0₁ hr1₁] :
        η * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ f (t₂ : ℝ) - f (t₁ : ℝ)).trans hf_diff
  exact (le_div_iff₀ hη).mpr (by linarith)

private lemma hasDerivAt_sqrt_sq_add_sq (c ρ x : ℝ) (hpos : 0 < Real.sqrt ((x + c) ^ 2 + ρ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t + c) ^ 2 + ρ ^ 2))
      ((x + c) / Real.sqrt ((x + c) ^ 2 + ρ ^ 2)) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2 + ρ ^ 2) (2 * (x + c)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).add_const c).pow 2).add_const (ρ ^ 2)
  have hne : (x + c) ^ 2 + ρ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  have hcomp := (Real.hasDerivAt_sqrt hne).comp x hinner
  have heq : (1 / (2 * Real.sqrt ((x + c) ^ 2 + ρ ^ 2))) * (2 * (x + c)) =
      (x + c) / Real.sqrt ((x + c) ^ 2 + ρ ^ 2) := by field_simp [hpos.ne']
  exact heq ▸ hcomp

private lemma hasDerivAt_unit_slope (c ρ x : ℝ) (hpos : 0 < Real.sqrt ((x + c) ^ 2 + ρ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ (t + c) / Real.sqrt ((t + c) ^ 2 + ρ ^ 2))
      (ρ ^ 2 / Real.sqrt ((x + c) ^ 2 + ρ ^ 2) ^ 3) x := by
  have hdiv := ((hasDerivAt_id x).add_const c).div (hasDerivAt_sqrt_sq_add_sq c ρ x hpos) hpos.ne'
  have hsq : Real.sqrt ((x + c) ^ 2 + ρ ^ 2) ^ 2 = (x + c) ^ 2 + ρ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have heq : (1 * Real.sqrt ((x + c) ^ 2 + ρ ^ 2) -
      (x + c) * ((x + c) / Real.sqrt ((x + c) ^ 2 + ρ ^ 2))) /
      Real.sqrt ((x + c) ^ 2 + ρ ^ 2) ^ 2 =
      ρ ^ 2 / Real.sqrt ((x + c) ^ 2 + ρ ^ 2) ^ 3 := by
    field_simp [hpos.ne']
    rw [show Real.sqrt ((x + c) ^ 2 + ρ ^ 2) ^ 2 = (x + c) ^ 2 + ρ ^ 2 from hsq]; ring
  exact heq ▸ hdiv

private lemma card_waveDiff_monotone_interval {S : Finset ℤ} {I : Set ℝ}
    (hI : Convex ℝ I) {g g' : ℝ → ℝ}
    (hderiv : ∀ x ∈ I, HasDerivAt g (g' x) x)
    (hmono : MonotoneOn g' I ∨ AntitoneOn g' I)
    {η : ℝ} (hη : 0 < η) (pos : Bool)
    (hmem : ∀ t ∈ S, (t : ℝ) ∈ I)
    (hval : ∀ t ∈ S, |g (t : ℝ)| ≤ 2)
    (hslope : ∀ t ∈ S, η ≤ (if pos then (1 : ℝ) else -1) * g' (t : ℝ)) :
    (S.card : ℝ) ≤ 1 + 4 / η := by
  refine card_finset_Icc_int_bound (by positivity) fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp only [sub_self]; positivity
  have hlt_real : (t₁ : ℝ) < (t₂ : ℝ) := by exact_mod_cast hlt
  have hIcc_sub := hI.ordConnected.out (hmem t₁ ht₁) (hmem t₂ ht₂)
  obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt_real
    (fun x hx ↦ (hderiv x (hIcc_sub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (hIcc_sub (Set.Ioo_subset_Icc_self hx)))
  have hξ_mem : ξ ∈ I := hIcc_sub (Set.Ioo_subset_Icc_self hξ)
  have hξ_slope : η ≤ (if pos then (1 : ℝ) else -1) * g' ξ := by
    have hs1 := hslope t₁ ht₁; have hs2 := hslope t₂ ht₂
    rcases hmono with hmon | hant
    · have hle1 := hmon (hmem t₁ ht₁) hξ_mem hξ.1.le
      have hle2 := hmon hξ_mem (hmem t₂ ht₂) hξ.2.le
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hs2 ⊢; linarith
      · simp only [↓reduceIte, one_mul] at hs1 ⊢; linarith
    · have hle1 := hant (hmem t₁ ht₁) hξ_mem hξ.1.le
      have hle2 := hant hξ_mem (hmem t₂ ht₂) hξ.2.le
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hs1 ⊢; linarith
      · simp only [↓reduceIte, one_mul] at hs2 ⊢; linarith
  have hdiff_pos : (0 : ℝ) < (t₂ : ℝ) - (t₁ : ℝ) := sub_pos.mpr hlt_real
  have habs_g : |g (t₂ : ℝ) - g (t₁ : ℝ)| ≤ 4 := by
    have hv1 := abs_le.mp (hval t₁ ht₁); have hv2 := abs_le.mp (hval t₂ ht₂)
    rw [abs_le]; constructor <;> linarith
  have hmul_eq : g' ξ * ((t₂ : ℝ) - (t₁ : ℝ)) = g (t₂ : ℝ) - g (t₁ : ℝ) := by
    rw [hslope_eq, div_mul_cancel₀ _ hdiff_pos.ne']
  have h1 := mul_le_mul_of_nonneg_right hξ_slope hdiff_pos.le
  have h2 : ((if pos then (1 : ℝ) else -1) * g' ξ) * ((t₂ : ℝ) - (t₁ : ℝ)) ≤
      |g (t₂ : ℝ) - g (t₁ : ℝ)| := by
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      rw [hmul_eq]; exact neg_le_abs _
    · simp only [↓reduceIte, one_mul]; rw [hmul_eq]; exact le_abs_self _
  exact (le_div_iff₀ hη).mpr (by linarith)

private lemma quadratic_three_intervals (α β γ : ℝ) :
    ∃ r₁ r₂ : ℝ, r₁ ≤ r₂ ∧
      ((∀ t ≤ r₁, 0 ≤ α * t ^ 2 + β * t + γ) ∨ (∀ t ≤ r₁, α * t ^ 2 + β * t + γ ≤ 0)) ∧
      ((∀ t ∈ Set.Icc r₁ r₂, 0 ≤ α * t ^ 2 + β * t + γ) ∨
        (∀ t ∈ Set.Icc r₁ r₂, α * t ^ 2 + β * t + γ ≤ 0)) ∧
      ((∀ t ≥ r₂, 0 ≤ α * t ^ 2 + β * t + γ) ∨ (∀ t ≥ r₂, α * t ^ 2 + β * t + γ ≤ 0)) := by
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ
      rcases le_total 0 γ with hγ | hγ
      · exact ⟨0, 0, le_rfl, Or.inl fun _ _ ↦ by simpa using hγ,
          Or.inl fun _ _ ↦ by simpa using hγ, Or.inl fun _ _ ↦ by simpa using hγ⟩
      · exact ⟨0, 0, le_rfl, Or.inr fun _ _ ↦ by simpa using hγ,
          Or.inr fun _ _ ↦ by simpa using hγ, Or.inr fun _ _ ↦ by simpa using hγ⟩
    · let r := -γ / β
      have hbr : β * r = -γ := mul_div_cancel₀ (-γ) hβ
      refine ⟨r, r, le_rfl, ?_, Or.inl fun t ht ↦ by
        rw [le_antisymm ht.2 ht.1]; linarith, ?_⟩
      · rcases lt_or_gt_of_ne hβ with hβn | hβp
        · exact Or.inl fun t ht ↦ by
            have := mul_le_mul_of_nonpos_left ht hβn.le; linarith
        · exact Or.inr fun t ht ↦ by
            have := mul_le_mul_of_nonneg_left ht hβp.le; linarith
      · rcases lt_or_gt_of_ne hβ with hβn | hβp
        · exact Or.inr fun t ht ↦ by
            have := mul_le_mul_of_nonpos_left ht hβn.le; linarith
        · exact Or.inl fun t ht ↦ by
            have := mul_le_mul_of_nonneg_left ht hβp.le; linarith
  · let Δ := β ^ 2 - 4 * α * γ
    have hid : ∀ t : ℝ, 4 * α * (α * t ^ 2 + β * t + γ) = (2 * α * t + β) ^ 2 - Δ := fun t ↦ by
      dsimp [Δ]; ring
    by_cases hΔ : Δ < 0
    · have hpos4 : ∀ t : ℝ, 0 < 4 * α * (α * t ^ 2 + β * t + γ) := fun t ↦ by
        rw [hid]; nlinarith [sq_nonneg (2 * α * t + β)]
      rcases lt_or_gt_of_ne hα with hαn | hαp
      · exact ⟨0, 0, le_rfl, Or.inr fun t _ ↦ by nlinarith [hpos4 t],
          Or.inr fun t _ ↦ by nlinarith [hpos4 t], Or.inr fun t _ ↦ by nlinarith [hpos4 t]⟩
      · exact ⟨0, 0, le_rfl, Or.inl fun t _ ↦ by nlinarith [hpos4 t],
          Or.inl fun t _ ↦ by nlinarith [hpos4 t], Or.inl fun t _ ↦ by nlinarith [hpos4 t]⟩
    · push Not at hΔ
      let s := Real.sqrt Δ
      have hs0 : 0 ≤ s := Real.sqrt_nonneg Δ
      have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
      have hfactor : ∀ r₁ r₂ : ℝ, 2 * α * r₁ + 2 * α * r₂ = -2 * β →
          (2 * α * r₁) * (2 * α * r₂) = β ^ 2 - Δ →
          ∀ t : ℝ, α * t ^ 2 + β * t + γ = α * (t - r₁) * (t - r₂) := by
        intro r₁ r₂ hsum hprod t
        have h1 : r₁ + r₂ = -β / α := by rw [eq_div_iff hα]; linarith
        have h2 : r₁ * r₂ = γ / α := by
          rw [eq_div_iff hα]
          apply mul_left_cancel₀ (by positivity : 4 * α ≠ 0)
          calc 4 * α * (r₁ * r₂ * α) = (2 * α * r₁) * (2 * α * r₂) := by ring
            _ = β ^ 2 - Δ := hprod
            _ = 4 * α * γ := by dsimp [Δ]; ring
        calc α * t ^ 2 + β * t + γ
            = α * t ^ 2 - α * (-β / α) * t + α * (γ / α) := by field_simp [hα]; ring
          _ = α * t ^ 2 - α * (r₁ + r₂) * t + α * (r₁ * r₂) := by rw [h1, h2]
          _ = α * (t - r₁) * (t - r₂) := by ring
      rcases lt_or_gt_of_ne hα with hαn | hαp
      · let r₁ := (-β + s) / (2 * α); let r₂ := (-β - s) / (2 * α)
        have hr12 : r₁ ≤ r₂ := div_le_div_of_nonpos_of_le (by linarith) (by linarith)
        have hr1 : 2 * α * r₁ = -β + s := mul_div_cancel₀ _ (by linarith)
        have hr2 : 2 * α * r₂ = -β - s := mul_div_cancel₀ _ (by linarith)
        have hfac := hfactor r₁ r₂ (by linarith) (by rw [hr1, hr2, ← hs_sq]; ring)
        refine ⟨r₁, r₂, hr12, ?_, ?_, ?_⟩
        · exact Or.inr fun t ht ↦ by
            rw [hfac]
            have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
              (sub_nonpos.mpr (ht.trans hr12))
            nlinarith
        · exact Or.inl fun t ht ↦ by
            rw [hfac]
            have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)
            nlinarith
        · exact Or.inr fun t ht ↦ by
            rw [hfac]
            have := mul_nonneg (sub_nonneg.mpr (hr12.trans ht)) (sub_nonneg.mpr ht)
            nlinarith
      · let r₁ := (-β - s) / (2 * α); let r₂ := (-β + s) / (2 * α)
        have hr12 : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) (by linarith)
        have hr1 : 2 * α * r₁ = -β - s := mul_div_cancel₀ _ (by linarith)
        have hr2 : 2 * α * r₂ = -β + s := mul_div_cancel₀ _ (by linarith)
        have hfac := hfactor r₁ r₂ (by linarith) (by rw [hr1, hr2, ← hs_sq]; ring)
        refine ⟨r₁, r₂, hr12, ?_, ?_, ?_⟩
        · exact Or.inl fun t ht ↦ by
            rw [hfac]
            have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
              (sub_nonpos.mpr (ht.trans hr12))
            nlinarith
        · exact Or.inr fun t ht ↦ by
            rw [hfac]
            have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)
            nlinarith
        · exact Or.inl fun t ht ↦ by
            rw [hfac]
            have := mul_nonneg (sub_nonneg.mpr (hr12.trans ht)) (sub_nonneg.mpr ht)
            nlinarith

private lemma monotoneOn_unit_slope_sub_const {I : Set ℝ} (hI : Convex ℝ I)
    (c ρ₁ sgn : ℝ) (hpos : ∀ x ∈ I, 0 < Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2))
    (hsign : ∀ x ∈ I, Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = sgn * x ∧ x ≠ 0) :
    MonotoneOn (fun x : ℝ ↦
      (x + c) / Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) - x / Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2)) I := by
  have heq : Set.EqOn
      (fun x : ℝ ↦ (x + c) / Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) -
        x / Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2))
      (fun x : ℝ ↦ (x + c) / Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) - sgn⁻¹) I := fun x hx ↦ by
    obtain ⟨hsq, hx0⟩ := hsign x hx
    dsimp only
    rw [hsq, mul_comm sgn x, ← div_div, div_self hx0, one_div]
  refine MonotoneOn.congr (fun x hx y hy hxy ↦ ?_) heq.symm
  have h1 : MonotoneOn (fun t : ℝ ↦ (t + c) / Real.sqrt ((t + c) ^ 2 + ρ₁ ^ 2)) I :=
    monotoneOn_of_hasDerivWithinAt_nonneg hI
      (fun z hz ↦ (hasDerivAt_unit_slope c ρ₁ z (hpos z hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hasDerivAt_unit_slope c ρ₁ z (hpos z (interior_subset hz))).hasDerivWithinAt)
      (fun z _ ↦ by positivity)
  linarith [h1 hx hy hxy]

private lemma antitoneOn_unit_slope_of_rho1_zero {I : Set ℝ} (hI : Convex ℝ I)
    (c ρ₀ sgn : ℝ) (hpos : ∀ x ∈ I, 0 < Real.sqrt (x ^ 2 + ρ₀ ^ 2))
    (hsign : ∀ x ∈ I, Real.sqrt ((x + c) ^ 2 + (0 : ℝ) ^ 2) = sgn * (x + c) ∧ x + c ≠ 0) :
    AntitoneOn (fun x : ℝ ↦
      (x + c) / Real.sqrt ((x + c) ^ 2 + (0 : ℝ) ^ 2) - x / Real.sqrt (x ^ 2 + ρ₀ ^ 2)) I := by
  have heq : Set.EqOn
      (fun x : ℝ ↦ (x + c) / Real.sqrt ((x + c) ^ 2 + (0 : ℝ) ^ 2) -
        x / Real.sqrt (x ^ 2 + ρ₀ ^ 2))
      (fun x : ℝ ↦ sgn⁻¹ - (x + 0) / Real.sqrt ((x + 0) ^ 2 + ρ₀ ^ 2)) I := fun x hx ↦ by
    obtain ⟨hsq, hx0⟩ := hsign x hx
    dsimp only
    rw [hsq, mul_comm sgn (x + c), ← div_div, div_self hx0, one_div]; simp
  refine AntitoneOn.congr (fun x hx y hy hxy ↦ ?_) heq.symm
  have h1 : MonotoneOn (fun t : ℝ ↦ (t + 0) / Real.sqrt ((t + 0) ^ 2 + ρ₀ ^ 2)) I :=
    monotoneOn_of_hasDerivWithinAt_nonneg hI
      (fun z hz ↦
        (hasDerivAt_unit_slope 0 ρ₀ z (by simpa using hpos z hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦
        (hasDerivAt_unit_slope 0 ρ₀ z
          (by simpa using hpos z (interior_subset hz))).hasDerivWithinAt)
      (fun z _ ↦ by positivity)
  linarith [h1 hx hy hxy]

private lemma card_waveDiff_rho0_zero_rho1_zero (B : ℕ) (c m η : ℝ) (hη : 0 < η) (pos : Bool)
    [DecidablePred fun t : ℤ ↦
      1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) ∧
      1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
        Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) - m| ≤ 2 ∧
      η ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
          (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2))] :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
        1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) ∧
        1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) ∧
        |Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
          Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) - m| ≤ 2 ∧
        η ≤ (if pos then (1 : ℝ) else -1) *
          (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
            (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2))).card : ℝ) ≤
      6 + 24 / η := by
  classical
  let S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
    1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) ∧
    1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) ∧
    |Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
      Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2) - m| ≤ 2 ∧
    η ≤ (if pos then (1 : ℝ) else -1) *
      (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + (0 : ℝ) ^ 2) -
        (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + (0 : ℝ) ^ 2))
  change (S.card : ℝ) ≤ 6 + 24 / η
  have hsqrt_neg : ∀ x : ℝ, x < 0 → Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = -x := fun x hx ↦ by
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hx]
  have hsqrt_pos : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = x := fun x hx ↦ by
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hx]
  let P1 : Finset ℤ := S.filter fun t : ℤ ↦ (t : ℝ) < 0 ∧ 0 ≤ (t : ℝ) + c
  let P2 : Finset ℤ := S.filter fun t : ℤ ↦ 0 ≤ (t : ℝ) ∧ (t : ℝ) + c < 0
  have hP1_card : (P1.card : ℝ) ≤ 1 + 4 / η := by
    refine card_finset_Icc_int_bound (by positivity) fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
    simp only [P1, S, Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨⟨_, h0₁, h1₁, hm₁, hs₁⟩, htn₁, htcp₁⟩
    rcases ht₂ with ⟨⟨_, h0₂, h1₂, hm₂, _⟩, htn₂, htcp₂⟩
    rw [hsqrt_neg _ htn₁] at h0₁ hm₁ hs₁
    rw [hsqrt_pos _ htcp₁] at h1₁ hm₁ hs₁
    rw [hsqrt_neg _ htn₂] at h0₂ hm₂
    rw [hsqrt_pos _ htcp₂] at h1₂ hm₂
    rw [div_neg, div_self (by linarith), div_self (by linarith)] at hs₁
    have hη_le : η ≤ 2 := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hs₁; linarith
      · simp only [↓reduceIte, one_mul] at hs₁; linarith
    rw [abs_le] at hm₁ hm₂
    have hgap : 2 * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hη_le (sub_nonneg.mpr (Int.cast_le.mpr ht₁₂))
    exact (le_div_iff₀ hη).mpr (by linarith)
  have hP2_card : (P2.card : ℝ) ≤ 1 + 4 / η := by
    refine card_finset_Icc_int_bound (by positivity) fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
    simp only [P2, S, Finset.mem_filter] at ht₁ ht₂
    rcases ht₁ with ⟨⟨_, h0₁, h1₁, hm₁, hs₁⟩, htp₁, htcn₁⟩
    rcases ht₂ with ⟨⟨_, h0₂, h1₂, hm₂, _⟩, htp₂, htcn₂⟩
    rw [hsqrt_pos _ htp₁] at h0₁ hm₁ hs₁
    rw [hsqrt_neg _ htcn₁] at h1₁ hm₁ hs₁
    rw [hsqrt_pos _ htp₂] at h0₂ hm₂
    rw [hsqrt_neg _ htcn₂] at h1₂ hm₂
    rw [div_neg, div_self (by linarith), div_self (by linarith)] at hs₁
    have hη_le : η ≤ 2 := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hs₁; linarith
      · simp only [↓reduceIte, one_mul] at hs₁; linarith
    rw [abs_le] at hm₁ hm₂
    have hgap : 2 * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ 4 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hη_le (sub_nonneg.mpr (Int.cast_le.mpr ht₁₂))
    exact (le_div_iff₀ hη).mpr (by linarith)
  have hsub : S ⊆ P1 ∪ P2 := by
    intro t ht
    have htS := ht
    simp only [S, Finset.mem_filter] at htS
    rcases htS with ⟨_, h0, h1, _, hslope⟩
    simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge (t : ℝ) 0 with htn | htp <;> rcases lt_or_ge ((t : ℝ) + c) 0 with htcn | htcp
    · rw [hsqrt_neg _ htn] at h0 hslope
      rw [hsqrt_neg _ htcn] at h1 hslope
      rw [div_neg, div_neg, div_self (by linarith), div_self (by linarith)] at hslope
      simp only [sub_self, mul_zero] at hslope
      linarith
    · exact Or.inl ⟨ht, htn, htcp⟩
    · exact Or.inr ⟨ht, htp, htcn⟩
    · rw [hsqrt_pos _ htp] at h0 hslope
      rw [hsqrt_pos _ htcp] at h1 hslope
      rw [div_self (by linarith), div_self (by linarith)] at hslope
      simp only [sub_self, mul_zero] at hslope
      linarith
  have hcard : (S.card : ℝ) ≤ (P1.card : ℝ) + (P2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le P1 P2)
  have hpos_div : 0 ≤ 4 / η := by positivity
  have h24 : (24 : ℝ) / η = 6 * (4 / η) := by ring
  rw [h24]; linarith

/-- One-dimensional fiber bound for the wave difference phase. -/
theorem card_waveDiff_fiber_le (B : ℕ) (c ρ₀ ρ₁ m η : ℝ) (hη : 0 < η) (pos : Bool)
    [DecidablePred fun t : ℤ ↦
      1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
      1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 2 ∧
      η ≤ (if pos then (1 : ℝ) else -1) *
        (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
          (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))] :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
        1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
        1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
        |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 2 ∧
        η ≤ (if pos then (1 : ℝ) else -1) *
          (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
            (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))).card : ℝ) ≤
      6 + 24 / η := by
  classical
  let S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun t : ℤ ↦
    1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
    1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
    |Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) - m| ≤ 2 ∧
    η ≤ (if pos then (1 : ℝ) else -1) *
      (((t : ℝ) + c) / Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) -
        (t : ℝ) / Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2))
  change (S.card : ℝ) ≤ 6 + 24 / η
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) - Real.sqrt (x ^ 2 + ρ₀ ^ 2) - m
  let g' : ℝ → ℝ := fun x ↦
    (x + c) / Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) - x / Real.sqrt (x ^ 2 + ρ₀ ^ 2)
  have hS_props : ∀ t ∈ S, 1 / 2 ≤ Real.sqrt ((t : ℝ) ^ 2 + ρ₀ ^ 2) ∧
      1 ≤ Real.sqrt (((t : ℝ) + c) ^ 2 + ρ₁ ^ 2) ∧
      |g (t : ℝ)| ≤ 2 ∧
      η ≤ (if pos then (1 : ℝ) else -1) * g' (t : ℝ) := fun t ht ↦
    (Finset.mem_filter.mp ht).2
  have hpos_div : 0 ≤ 4 / η := by positivity
  have h24 : (24 : ℝ) / η = 6 * (4 / η) := by ring
  by_cases hρ₀ : ρ₀ = 0
  · subst hρ₀
    by_cases hρ₁ : ρ₁ = 0
    · subst hρ₁; exact card_waveDiff_rho0_zero_rho1_zero B c m η hη pos
    · have hρ₁_pos : ∀ x : ℝ, 0 < Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) := fun x ↦
        Real.sqrt_pos.mpr (by positivity)
      let Sneg := S.filter fun t : ℤ ↦ (t : ℝ) < 0
      let Spos := S.filter fun t : ℤ ↦ 0 ≤ (t : ℝ)
      have hsub2 : S ⊆ Sneg ∪ Spos := fun t ht ↦ by
        simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter]
        rcases lt_or_ge (t : ℝ) 0 with h | h <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
      have hneg : (Sneg.card : ℝ) ≤ 1 + 4 / η := by
        refine card_waveDiff_monotone_interval (convex_Iic (-1 / 2)) (fun x hx ↦ ?_)
          (Or.inl (monotoneOn_unit_slope_sub_const (convex_Iic _) c ρ₁ (-1)
            (fun x _ ↦ hρ₁_pos x) fun x hx ↦ by
              have hxn : x < 0 := lt_of_le_of_lt hx (by norm_num)
              rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hxn]
              exact ⟨by ring, hxn.ne⟩))
          hη pos (fun t ht ↦ ?_)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
        · have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + (0 : ℝ) ^ 2) := by
            have hxn : x < 0 := lt_of_le_of_lt hx (by norm_num)
            rw [add_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
              Real.sqrt_sq_eq_abs, abs_of_neg hxn]
            linarith
          have hd0 := hasDerivAt_sqrt_sq_add_sq 0 0 x hx0
          simp only [add_zero] at hd0
          exact ((hasDerivAt_sqrt_sq_add_sq c ρ₁ x (hρ₁_pos x)).sub hd0).sub_const m
        · obtain ⟨h0, _, _, _⟩ := hS_props t (Finset.mem_filter.mp ht).1
          have htn : (t : ℝ) < 0 := (Finset.mem_filter.mp ht).2
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg htn] at h0
          change (t : ℝ) ≤ -1 / 2; linarith
      have hpos_card : (Spos.card : ℝ) ≤ 1 + 4 / η := by
        refine card_waveDiff_monotone_interval (convex_Ici (1 / 2)) (fun x hx ↦ ?_)
          (Or.inl (monotoneOn_unit_slope_sub_const (convex_Ici _) c ρ₁ 1
            (fun x _ ↦ hρ₁_pos x) fun x hx ↦ by
              have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx
              rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hxp.le]
              exact ⟨by ring, hxp.ne'⟩))
          hη pos (fun t ht ↦ ?_)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
        · have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + (0 : ℝ) ^ 2) := by
            have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx
            rw [add_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hxp.le]
            linarith
          have hd0 := hasDerivAt_sqrt_sq_add_sq 0 0 x hx0
          simp only [add_zero] at hd0
          exact ((hasDerivAt_sqrt_sq_add_sq c ρ₁ x (hρ₁_pos x)).sub hd0).sub_const m
        · obtain ⟨h0, _, _, _⟩ := hS_props t (Finset.mem_filter.mp ht).1
          have htp : 0 ≤ (t : ℝ) := (Finset.mem_filter.mp ht).2
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
            Real.sqrt_sq_eq_abs, abs_of_nonneg htp] at h0
          exact h0
      have hcard : (S.card : ℝ) ≤ (Sneg.card : ℝ) + (Spos.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le Sneg Spos)
      rw [h24]; linarith
  · have hρ₀_pos : ∀ x : ℝ, 0 < Real.sqrt (x ^ 2 + ρ₀ ^ 2) := fun x ↦
      Real.sqrt_pos.mpr (by positivity)
    by_cases hρ₁ : ρ₁ = 0
    · subst hρ₁
      let Sneg := S.filter fun t : ℤ ↦ (t : ℝ) + c < 0
      let Spos := S.filter fun t : ℤ ↦ 0 ≤ (t : ℝ) + c
      have hsub2 : S ⊆ Sneg ∪ Spos := fun t ht ↦ by
        simp only [Sneg, Spos, Finset.mem_union, Finset.mem_filter]
        rcases lt_or_ge ((t : ℝ) + c) 0 with h | h <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
      have hneg : (Sneg.card : ℝ) ≤ 1 + 4 / η := by
        refine card_waveDiff_monotone_interval (convex_Iic (-1 - c)) (fun x hx ↦ ?_)
          (Or.inr (antitoneOn_unit_slope_of_rho1_zero (convex_Iic _) c ρ₀ (-1)
            (fun x _ ↦ hρ₀_pos x) fun x hx ↦ by
              have hxn : x + c < 0 := by have : x ≤ -1 - c := hx; linarith
              rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hxn]
              exact ⟨by ring, hxn.ne⟩))
          hη pos (fun t ht ↦ ?_)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
        · have hxc : x + c < 0 := by have : x ≤ -1 - c := hx; linarith
          have hx1 : 0 < Real.sqrt ((x + c) ^ 2 + (0 : ℝ) ^ 2) := by
            rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hxc]
            linarith
          have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + ρ₀ ^ 2) := by simpa using hρ₀_pos x
          have hd0 := hasDerivAt_sqrt_sq_add_sq 0 ρ₀ x hx0
          simp only [add_zero] at hd0
          exact ((hasDerivAt_sqrt_sq_add_sq c 0 x hx1).sub hd0).sub_const m
        · obtain ⟨_, h1, _, _⟩ := hS_props t (Finset.mem_filter.mp ht).1
          have htn : (t : ℝ) + c < 0 := (Finset.mem_filter.mp ht).2
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg htn] at h1
          change (t : ℝ) ≤ -1 - c; linarith
      have hpos_card : (Spos.card : ℝ) ≤ 1 + 4 / η := by
        refine card_waveDiff_monotone_interval (convex_Ici (1 - c)) (fun x hx ↦ ?_)
          (Or.inr (antitoneOn_unit_slope_of_rho1_zero (convex_Ici _) c ρ₀ 1
            (fun x _ ↦ hρ₀_pos x) fun x hx ↦ by
              have hxp : 0 < x + c := by have : 1 - c ≤ x := hx; linarith
              rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hxp.le]
              exact ⟨by ring, hxp.ne'⟩))
          hη pos (fun t ht ↦ ?_)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
        · have hxc : 0 < x + c := by have : 1 - c ≤ x := hx; linarith
          have hx1 : 0 < Real.sqrt ((x + c) ^ 2 + (0 : ℝ) ^ 2) := by
            rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hxc.le]; linarith
          have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + ρ₀ ^ 2) := by simpa using hρ₀_pos x
          have hd0 := hasDerivAt_sqrt_sq_add_sq 0 ρ₀ x hx0
          simp only [add_zero] at hd0
          exact ((hasDerivAt_sqrt_sq_add_sq c 0 x hx1).sub hd0).sub_const m
        · obtain ⟨_, h1, _, _⟩ := hS_props t (Finset.mem_filter.mp ht).1
          have htp : 0 ≤ (t : ℝ) + c := (Finset.mem_filter.mp ht).2
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
            Real.sqrt_sq_eq_abs, abs_of_nonneg htp] at h1
          change 1 - c ≤ (t : ℝ); linarith
      have hcard : (S.card : ℝ) ≤ (Sneg.card : ℝ) + (Spos.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le Sneg Spos)
      rw [h24]; linarith
    · have hρ₁_pos : ∀ x : ℝ, 0 < Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) := fun x ↦
        Real.sqrt_pos.mpr (by positivity)
      have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
        have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + ρ₀ ^ 2) := by simpa using hρ₀_pos x
        have hd0 := hasDerivAt_sqrt_sq_add_sq 0 ρ₀ x hx0
        simp only [add_zero] at hd0
        exact ((hasDerivAt_sqrt_sq_add_sq c ρ₁ x (hρ₁_pos x)).sub hd0).sub_const m
      let g'' : ℝ → ℝ := fun x ↦
        ρ₁ ^ 2 / Real.sqrt ((x + c) ^ 2 + ρ₁ ^ 2) ^ 3 -
          ρ₀ ^ 2 / Real.sqrt (x ^ 2 + ρ₀ ^ 2) ^ 3
      have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
        have hx0 : 0 < Real.sqrt ((x + 0) ^ 2 + ρ₀ ^ 2) := by simpa using hρ₀_pos x
        have hd0 := hasDerivAt_unit_slope 0 ρ₀ x hx0
        simp only [add_zero] at hd0
        exact (hasDerivAt_unit_slope c ρ₁ x (hρ₁_pos x)).sub hd0
      let A : ℝ := (ρ₁ ^ 4) ^ ((3 : ℕ)⁻¹ : ℝ)
      let B0 : ℝ := (ρ₀ ^ 4) ^ ((3 : ℕ)⁻¹ : ℝ)
      have hA3 : A ^ 3 = ρ₁ ^ 4 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
      have hB3 : B0 ^ 3 = ρ₀ ^ 4 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
      have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
      have hB0 : 0 ≤ B0 := Real.rpow_nonneg (by positivity) _
      let α : ℝ := A - B0
      let β : ℝ := -2 * B0 * c
      let γ : ℝ := A * ρ₀ ^ 2 - B0 * (c ^ 2 + ρ₁ ^ 2)
      have hP_eq : ∀ t : ℝ, α * t ^ 2 + β * t + γ =
          A * (t ^ 2 + ρ₀ ^ 2) - B0 * ((t + c) ^ 2 + ρ₁ ^ 2) := fun t ↦ by
        dsimp [α, β, γ]; ring
      have hsign_iff : ∀ t : ℝ,
          (0 ≤ α * t ^ 2 + β * t + γ ↔ 0 ≤ g'' t) ∧
          (α * t ^ 2 + β * t + γ ≤ 0 ↔ g'' t ≤ 0) := by
        intro t
        set u := Real.sqrt ((t + c) ^ 2 + ρ₁ ^ 2)
        set v := Real.sqrt (t ^ 2 + ρ₀ ^ 2)
        have hu : 0 < u := hρ₁_pos t; have hv : 0 < v := hρ₀_pos t
        have hu2 : u ^ 2 = (t + c) ^ 2 + ρ₁ ^ 2 := Real.sq_sqrt (by positivity)
        have hv2 : v ^ 2 = t ^ 2 + ρ₀ ^ 2 := Real.sq_sqrt (by positivity)
        have h1 : 0 ≤ g'' t ↔ ρ₀ ^ 2 * u ^ 3 ≤ ρ₁ ^ 2 * v ^ 3 := by
          dsimp [g'']; rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : g'' t ≤ 0 ↔ ρ₁ ^ 2 * v ^ 3 ≤ ρ₀ ^ 2 * u ^ 3 := by
          dsimp [g'']; rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcube : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≤ y ↔ x ^ 3 ≤ y ^ 3) := fun x y hx hy ↦
          ⟨fun h ↦ by gcongr, fun h ↦ by
            by_contra hlt
            push Not at hlt
            have hlt3 : y ^ 3 < x ^ 3 := pow_lt_pow_left₀ hlt hy (by norm_num)
            linarith⟩
        have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x ≤ y ↔ x ^ 2 ≤ y ^ 2) := fun x y hx hy ↦
          ⟨fun h ↦ by gcongr, fun h ↦ by
            by_contra hlt
            push Not at hlt
            have hlt2 : y ^ 2 < x ^ 2 := pow_lt_pow_left₀ hlt hy (by norm_num)
            linarith⟩
        have hc1 : (B0 * u ^ 2) ^ 3 = (ρ₀ ^ 2 * u ^ 3) ^ 2 := by
          calc (B0 * u ^ 2) ^ 3 = B0 ^ 3 * (u ^ 3) ^ 2 := by ring
            _ = ρ₀ ^ 4 * (u ^ 3) ^ 2 := by rw [hB3]
            _ = (ρ₀ ^ 2 * u ^ 3) ^ 2 := by ring
        have hc2 : (A * v ^ 2) ^ 3 = (ρ₁ ^ 2 * v ^ 3) ^ 2 := by
          calc (A * v ^ 2) ^ 3 = A ^ 3 * (v ^ 3) ^ 2 := by ring
            _ = ρ₁ ^ 4 * (v ^ 3) ^ 2 := by rw [hA3]
            _ = (ρ₁ ^ 2 * v ^ 3) ^ 2 := by ring
        rw [hP_eq, ← hv2, ← hu2]
        constructor
        · rw [h1, sub_nonneg, hcube _ _ (mul_nonneg hB0 (sq_nonneg u))
            (mul_nonneg hA0 (sq_nonneg v)), hc1, hc2, ← hsq _ _ (by positivity) (by positivity)]
        · rw [h2, sub_nonpos, hcube _ _ (mul_nonneg hA0 (sq_nonneg v))
            (mul_nonneg hB0 (sq_nonneg u)), hc1, hc2, ← hsq _ _ (by positivity) (by positivity)]
      obtain ⟨r₁, r₂, _, hI1, hI2, hI3⟩ := quadratic_three_intervals α β γ
      have hmono_of_sign : ∀ {I : Set ℝ}, Convex ℝ I →
          ((∀ t ∈ I, 0 ≤ α * t ^ 2 + β * t + γ) ∨
            (∀ t ∈ I, α * t ^ 2 + β * t + γ ≤ 0)) →
          MonotoneOn g' I ∨ AntitoneOn g' I := by
        intro I hI hsign
        rcases hsign with hposI | hnegI
        · exact Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg hI
            (fun z _ ↦ (hg'_deriv z).continuousAt.continuousWithinAt)
            (fun z _ ↦ (hg'_deriv z).hasDerivWithinAt)
            (fun z hz ↦ (hsign_iff z).1.mp (hposI z (interior_subset hz))))
        · exact Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos hI
            (fun z _ ↦ (hg'_deriv z).continuousAt.continuousWithinAt)
            (fun z _ ↦ (hg'_deriv z).hasDerivWithinAt)
            (fun z hz ↦ (hsign_iff z).2.mp (hnegI z (interior_subset hz))))
      let S1 := S.filter fun t : ℤ ↦ (t : ℝ) ≤ r₁
      let S2 := S.filter fun t : ℤ ↦ r₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ r₂
      let S3 := S.filter fun t : ℤ ↦ r₂ ≤ (t : ℝ)
      have hsub3 : S ⊆ S1 ∪ (S2 ∪ S3) := fun t ht ↦ by
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
        rcases le_total (t : ℝ) r₁ with h1 | h1
        · exact Or.inl ⟨ht, h1⟩
        · rcases le_total (t : ℝ) r₂ with h2 | h2
          · exact Or.inr (Or.inl ⟨ht, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨ht, h2⟩)
      have hS1 : (S1.card : ℝ) ≤ 1 + 4 / η :=
        card_waveDiff_monotone_interval (convex_Iic r₁) (fun x _ ↦ hg_deriv x)
          (hmono_of_sign (convex_Iic r₁) hI1) hη pos (fun t ht ↦ (Finset.mem_filter.mp ht).2)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
      have hS2 : (S2.card : ℝ) ≤ 1 + 4 / η :=
        card_waveDiff_monotone_interval (convex_Icc r₁ r₂) (fun x _ ↦ hg_deriv x)
          (hmono_of_sign (convex_Icc r₁ r₂) hI2) hη pos (fun t ht ↦ (Finset.mem_filter.mp ht).2)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
      have hS3 : (S3.card : ℝ) ≤ 1 + 4 / η :=
        card_waveDiff_monotone_interval (convex_Ici r₂) (fun x _ ↦ hg_deriv x)
          (hmono_of_sign (convex_Ici r₂) hI3) hη pos (fun t ht ↦ (Finset.mem_filter.mp ht).2)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.1)
          (fun t ht ↦ (hS_props t (Finset.mem_filter.mp ht).1).2.2.2)
      have hcard : (S.card : ℝ) ≤ (S1.card : ℝ) + ((S2.card : ℝ) + (S3.card : ℝ)) := by
        exact_mod_cast (Finset.card_le_card hsub3).trans
          ((Finset.card_union_le S1 (S2 ∪ S3)).trans
            (Nat.add_le_add_left (Finset.card_union_le S2 S3) _))
      rw [h24]; linarith

/-! ### 4. Algebraic Triangle-Altitude and Gradient Identities -/

private lemma inner_toEuclid_add {d : ℕ} (a n : Fin d → ℤ) :
    2 * @inner ℝ _ _ (toEuclid n) (toEuclid a) =
      ‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid a‖ ^ 2 - ‖toEuclid n‖ ^ 2 := by
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  rw [hadd, norm_add_sq_real, real_inner_comm]; ring

private lemma perp_proj_sq {d : ℕ} (a n : Fin d → ℤ) (ha : ‖toEuclid a‖ ≠ 0) :
    let t := @inner ℝ _ _ (toEuclid n) (toEuclid a) / ‖toEuclid a‖ ^ 2
    ‖toEuclid n - t • toEuclid a‖ ^ 2 =
      ((‖toEuclid (a + n)‖ + ‖toEuclid n‖) ^ 2 - ‖toEuclid a‖ ^ 2) *
        (‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2) /
          (4 * ‖toEuclid a‖ ^ 2) := by
  intro t
  have hnorm : ‖toEuclid n - t • toEuclid a‖ ^ 2 =
      ‖toEuclid n‖ ^ 2 - 2 * t * @inner ℝ _ _ (toEuclid n) (toEuclid a) +
        t ^ 2 * ‖toEuclid a‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hnorm]
  have hinner := inner_toEuclid_add a n
  set x := ‖toEuclid n‖; set y := ‖toEuclid (a + n)‖; set z := ‖toEuclid a‖
  have ht : t = (y ^ 2 - z ^ 2 - x ^ 2) / (2 * z ^ 2) := by dsimp [t]; rw [← hinner]; ring
  have hi : @inner ℝ _ _ (toEuclid n) (toEuclid a) = (y ^ 2 - z ^ 2 - x ^ 2) / 2 := by
    rw [← hinner]; ring
  rw [ht, hi]; field_simp [ha]; ring

private lemma unit_sum_sq {d : ℕ} (a n : Fin d → ℤ)
    (hn : 0 < ‖toEuclid n‖) (han : 0 < ‖toEuclid (a + n)‖) :
    ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 =
      ((‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) *
        (‖toEuclid (a + n)‖ + ‖toEuclid n‖ + ‖toEuclid a‖)) /
          (‖toEuclid (a + n)‖ * ‖toEuclid n‖) := by
  set u := ‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n)
  set v := ‖toEuclid n‖⁻¹ • toEuclid n
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ han.ne']
  have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have huv_norm : ‖u + v‖ ^ 2 = 2 + 2 * @inner ℝ _ _ u v := by
    rw [norm_add_sq_real, hu, hv]; ring
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have huv_inner : @inner ℝ _ _ u v =
      (‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - ‖toEuclid a‖ ^ 2) /
        (2 * ‖toEuclid (a + n)‖ * ‖toEuclid n‖) := by
    have h1 : @inner ℝ _ _ u v =
        (‖toEuclid (a + n)‖⁻¹ * ‖toEuclid n‖⁻¹) *
          @inner ℝ _ _ (toEuclid (a + n)) (toEuclid n) := by
      dsimp [u, v]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have h2 : 2 * @inner ℝ _ _ (toEuclid (a + n)) (toEuclid n) =
        ‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - ‖toEuclid a‖ ^ 2 := by
      rw [show toEuclid a = toEuclid (a + n) - toEuclid n by rw [hadd, add_sub_cancel_right],
        norm_sub_sq_real]; ring
    rw [h1]; field_simp [han.ne', hn.ne']; linarith
  rw [huv_norm, huv_inner]; field_simp [han.ne', hn.ne']; ring

/-- Triangle-altitude bound for the wave sum phase. -/
theorem waveSum_perp_le {d : ℕ} {N : ℝ} (hN : 1 ≤ N) {a n : Fin d → ℤ}
    (ha : N / 4 ≤ ‖toEuclid a‖) (hn1 : N / 2 ≤ ‖toEuclid n‖) (hn2 : ‖toEuclid n‖ ≤ 2 * N) :
    ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤
      36 * N * (‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) := by
  have ha_pos : 0 < ‖toEuclid a‖ := by linarith
  refine ⟨@inner ℝ _ _ (toEuclid n) (toEuclid a) / ‖toEuclid a‖ ^ 2, ?_⟩
  rw [perp_proj_sq a n ha_pos.ne']
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have htri1 : ‖toEuclid (a + n)‖ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := by
    calc ‖toEuclid (a + n)‖ = ‖toEuclid a + toEuclid n‖ := by rw [hadd]
      _ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := norm_add_le _ _
  have htri2 : ‖toEuclid a‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := by
    calc ‖toEuclid a‖ = ‖toEuclid (a + n) - toEuclid n‖ := by rw [hadd, add_sub_cancel_right]
      _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := norm_sub_le _ _
  have htri3 : ‖toEuclid n‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := by
    calc ‖toEuclid n‖ = ‖toEuclid (a + n) - toEuclid a‖ := by rw [hadd, add_sub_cancel_left]
      _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := norm_sub_le _ _
  set x := ‖toEuclid n‖; set y := ‖toEuclid (a + n)‖; set z := ‖toEuclid a‖
  have htri1' : y ≤ z + x := htri1
  have htri2' : z ≤ y + x := htri2
  have htri3' : x ≤ y + z := htri3
  have hsum_nonneg : 0 ≤ y + x - z := by linarith
  have hdiff_nonneg1 : 0 ≤ z - (y - x) := by linarith
  have hdiff_nonneg2 : 0 ≤ z + (y - x) := by linarith
  have h1 : ((y + x) ^ 2 - z ^ 2) * (z ^ 2 - (y - x) ^ 2) =
      (y + x - z) * ((y + x + z) * (z - (y - x)) * (z + (y - x))) := by ring
  have h2 : (y + x + z) * (z - (y - x)) * (z + (y - x)) ≤ 144 * N * z ^ 2 := by
    have ha1 : y + x + z ≤ 2 * (x + z) := by linarith
    have ha2 : z - (y - x) ≤ 2 * x := by linarith
    have ha3 : z + (y - x) ≤ 2 * z := by linarith
    have hb1 : (y + x + z) * (z - (y - x)) * (z + (y - x)) ≤
        (2 * (x + z)) * (2 * x) * (2 * z) := by gcongr
    have hx0 : 0 ≤ x := by linarith
    have hxz : x + z ≤ 9 * z := by linarith
    have hb2 : (2 * (x + z)) * (2 * x) * (2 * z) ≤
        (2 * (9 * z)) * (2 * (2 * N)) * (2 * z) := by gcongr
    calc (y + x + z) * (z - (y - x)) * (z + (y - x))
        ≤ (2 * (x + z)) * (2 * x) * (2 * z) := hb1
      _ ≤ (2 * (9 * z)) * (2 * (2 * N)) * (2 * z) := hb2
      _ = 144 * N * z ^ 2 := by ring
  have h3 := mul_le_mul_of_nonneg_left h2 hsum_nonneg
  rw [h1, div_le_iff₀ (by positivity)]
  have h4 : (y + x - z) * (144 * N * z ^ 2) = 36 * N * (y + x - z) * (4 * z ^ 2) := by ring
  exact h3.trans_eq h4

/-- Gradient lower bound for the wave sum phase when $|a|$ is large. -/
theorem waveSum_grad_ge {d : ℕ} {N : ℝ} (hN : 1 ≤ N) {a n : Fin d → ℤ}
    (hn1 : N / 2 ≤ ‖toEuclid n‖) (hn2 : ‖toEuclid n‖ ≤ 2 * N) (han : 1 ≤ ‖toEuclid (a + n)‖) :
    (‖toEuclid (a + n)‖ + ‖toEuclid n‖ - ‖toEuclid a‖) / (2 * N) ≤
      ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
  have hx_pos : 0 < ‖toEuclid n‖ := by linarith
  have hy_pos : 0 < ‖toEuclid (a + n)‖ := by linarith
  rw [unit_sum_sq a n hx_pos hy_pos]
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have htri : ‖toEuclid a‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := by
    calc ‖toEuclid a‖ = ‖toEuclid (a + n) - toEuclid n‖ := by rw [hadd, add_sub_cancel_right]
      _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := norm_sub_le _ _
  set x := ‖toEuclid n‖; set y := ‖toEuclid (a + n)‖; set z := ‖toEuclid a‖
  have hnum_nonneg : 0 ≤ y + x - z := sub_nonneg.mpr htri
  have hge_y : y ≤ y + x + z := by linarith [norm_nonneg (toEuclid a)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (y + x - z) * (y * x) ≤ (y + x - z) * ((y + x + z) * (2 * N)) := by gcongr
    _ = (y + x - z) * (y + x + z) * (2 * N) := by ring

/-- Gradient lower bound for the wave sum phase when $|a| < N / 4$. -/
theorem waveSum_grad_small_a {d : ℕ} {N : ℝ} (hN : 1 ≤ N) {a n : Fin d → ℤ}
    (ha : ‖toEuclid a‖ < N / 4) (hn1 : N / 2 ≤ ‖toEuclid n‖) :
    N / 4 ≤ ‖toEuclid (a + n)‖ ∧
      1 ≤ ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) + ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 := by
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have han : N / 4 ≤ ‖toEuclid (a + n)‖ := by
    have htri : ‖toEuclid n‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := by
      calc ‖toEuclid n‖ = ‖toEuclid (a + n) - toEuclid a‖ := by rw [hadd, add_sub_cancel_left]
        _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := norm_sub_le _ _
    linarith
  refine ⟨han, ?_⟩
  have hx_pos : 0 < ‖toEuclid n‖ := by linarith
  have hy_pos : 0 < ‖toEuclid (a + n)‖ := by linarith
  rw [unit_sum_sq a n hx_pos hy_pos, one_le_div (by positivity)]
  set x := ‖toEuclid n‖; set y := ‖toEuclid (a + n)‖; set z := ‖toEuclid a‖
  have hz0 : 0 ≤ z := norm_nonneg _
  have hxy : (3 / 4 : ℝ) * x ^ 2 ≤ y ^ 2 + x ^ 2 - y * x := by nlinarith [sq_nonneg (y - x / 2)]
  have hzx : z ^ 2 < (N / 4) ^ 2 := by nlinarith
  have hxN : (N / 2) ^ 2 ≤ x ^ 2 := by nlinarith
  have hN2 : (N / 4) ^ 2 ≤ (3 / 4 : ℝ) * (N / 2) ^ 2 := by nlinarith
  have heq : (y + x - z) * (y + x + z) = (y ^ 2 + x ^ 2 - y * x - z ^ 2) + 3 * (y * x) := by
    ring
  nlinarith [mul_pos hy_pos hx_pos]

/-- Triangle-altitude bound for the wave difference phase. -/
theorem waveDiff_perp_le {d : ℕ} {a n : Fin d → ℤ}
    (ha : 0 < ‖toEuclid a‖) (hn : 0 < ‖toEuclid n‖) :
    ∃ t : ℝ, ‖toEuclid n - t • toEuclid a‖ ^ 2 ≤
      2 * ‖toEuclid n‖ * (1 + ‖toEuclid n‖ / ‖toEuclid a‖) *
        (‖toEuclid a‖ - |‖toEuclid (a + n)‖ - ‖toEuclid n‖|) := by
  refine ⟨@inner ℝ _ _ (toEuclid n) (toEuclid a) / ‖toEuclid a‖ ^ 2, ?_⟩
  rw [perp_proj_sq a n ha.ne']
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have htri1 : ‖toEuclid (a + n)‖ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := by
    calc ‖toEuclid (a + n)‖ = ‖toEuclid a + toEuclid n‖ := by rw [hadd]
      _ ≤ ‖toEuclid a‖ + ‖toEuclid n‖ := norm_add_le _ _
  have htri2 : ‖toEuclid a‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := by
    calc ‖toEuclid a‖ = ‖toEuclid (a + n) - toEuclid n‖ := by rw [hadd, add_sub_cancel_right]
      _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid n‖ := norm_sub_le _ _
  have htri3 : ‖toEuclid n‖ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := by
    calc ‖toEuclid n‖ = ‖toEuclid (a + n) - toEuclid a‖ := by rw [hadd, add_sub_cancel_left]
      _ ≤ ‖toEuclid (a + n)‖ + ‖toEuclid a‖ := norm_sub_le _ _
  set x := ‖toEuclid n‖; set y := ‖toEuclid (a + n)‖; set z := ‖toEuclid a‖
  have htri1' : y ≤ z + x := htri1
  have htri2' : z ≤ y + x := htri2
  have htri3' : x ≤ y + z := htri3
  have habs_le : |y - x| ≤ z := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_nonneg : 0 ≤ y + x - z := by linarith
  have hprod1 : (y + x) ^ 2 - z ^ 2 ≤ 2 * x * (2 * (x + z)) := by
    have h1 : (y + x) ^ 2 - z ^ 2 = (y + x - z) * (y + x + z) := by ring
    have h2 : y + x - z ≤ 2 * x := by linarith
    have h3 : y + x + z ≤ 2 * (x + z) := by linarith
    rw [h1]; gcongr
  have hprod2 : z ^ 2 - (y - x) ^ 2 = (z - |y - x|) * (z + |y - x|) := by
    rw [← sq_abs (y - x)]; ring
  have hprod2_le : z ^ 2 - (y - x) ^ 2 ≤ (z - |y - x|) * (2 * z) := by
    rw [hprod2]
    have h1 : 0 ≤ z - |y - x| := sub_nonneg.mpr habs_le
    have h2 : z + |y - x| ≤ 2 * z := by linarith
    gcongr
  have h2_nonneg : 0 ≤ z ^ 2 - (y - x) ^ 2 := by
    rw [hprod2]; exact mul_nonneg (sub_nonneg.mpr habs_le) (by positivity)
  have hnum := mul_le_mul hprod1 hprod2_le h2_nonneg (by positivity)
  have hrhs_eq : (2 * x * (1 + x / z) * (z - |y - x|)) * (4 * z ^ 2) =
      (2 * x * (2 * (x + z))) * ((z - |y - x|) * (2 * z)) := by
    field_simp [ha.ne']; ring
  rw [div_le_iff₀ (by positivity), hrhs_eq]
  exact hnum

/-- Exact identity for the squared gradient difference in the wave difference phase. -/
theorem waveDiff_grad_eq {d : ℕ} {a n : Fin d → ℤ}
    (hn : 0 < ‖toEuclid n‖) (han : 0 < ‖toEuclid (a + n)‖) :
    ‖‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n) - ‖toEuclid n‖⁻¹ • toEuclid n‖ ^ 2 =
      (‖toEuclid a‖ ^ 2 - (‖toEuclid (a + n)‖ - ‖toEuclid n‖) ^ 2) /
        (‖toEuclid n‖ * ‖toEuclid (a + n)‖) := by
  set u := ‖toEuclid (a + n)‖⁻¹ • toEuclid (a + n)
  set v := ‖toEuclid n‖⁻¹ • toEuclid n
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ han.ne']
  have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have huv_norm : ‖u - v‖ ^ 2 = 2 - 2 * @inner ℝ _ _ u v := by
    rw [norm_sub_sq_real, hu, hv]; ring
  have hadd : toEuclid (a + n) = toEuclid a + toEuclid n := by ext i; simp [toEuclid_apply]
  have huv_inner : @inner ℝ _ _ u v =
      (‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - ‖toEuclid a‖ ^ 2) /
        (2 * ‖toEuclid (a + n)‖ * ‖toEuclid n‖) := by
    have h1 : @inner ℝ _ _ u v =
        (‖toEuclid (a + n)‖⁻¹ * ‖toEuclid n‖⁻¹) *
          @inner ℝ _ _ (toEuclid (a + n)) (toEuclid n) := by
      dsimp [u, v]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have h2 : 2 * @inner ℝ _ _ (toEuclid (a + n)) (toEuclid n) =
        ‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - ‖toEuclid a‖ ^ 2 := by
      rw [show toEuclid a = toEuclid (a + n) - toEuclid n by rw [hadd, add_sub_cancel_right],
        norm_sub_sq_real]; ring
    rw [h1]; field_simp [han.ne', hn.ne']; linarith
  rw [huv_norm, huv_inner]; field_simp [han.ne', hn.ne']; ring

/-- Pigeonhole coordinate lower bound: every vector $v \in \mathbb{R}^d$ ($d \ge 1$) has a
signed coordinate $\pm v_i \ge \|v\| / \sqrt{d}$. -/
theorem exists_coord_ge_norm_div_sqrt {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ (i : Fin d) (pos : Bool),
      ‖v‖ / Real.sqrt (d : ℝ) ≤ (if pos then (1 : ℝ) else -1) * v.ofLp i := by
  by_contra h
  push Not at h
  have hcoord : ∀ i : Fin d, (v.ofLp i) ^ 2 < ‖v‖ ^ 2 / (d : ℝ) := fun i ↦ by
    have hpos := h i true; have hneg := h i false
    simp only [↓reduceIte, one_mul, Bool.false_eq_true, neg_one_mul] at hpos hneg
    have habs : |v.ofLp i| < ‖v‖ / Real.sqrt (d : ℝ) := abs_lt.mpr ⟨by linarith, hpos⟩
    have hsq := sq_lt_sq' (by linarith [abs_nonneg (v.ofLp i)]) habs
    rwa [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ ↦ hcoord i
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin d, (v.ofLp i) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_rhs : (∑ _i : Fin d, (‖v‖ ^ 2 / (d : ℝ))) = ‖v‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_pos
  linarith

end Papers.arxiv_2308_08411
