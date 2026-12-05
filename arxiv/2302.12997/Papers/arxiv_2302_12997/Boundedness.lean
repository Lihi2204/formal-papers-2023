module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davit Baramidze, Lars-Erik Persson, George
   Tephnadze, "Some new restricted maximal operators of Fej\'er means of Walsh-Fourier series in
   the space $H_{1/2}$", arXiv:2302.12997, https://arxiv.org/abs/2302.12997. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CantorDyadicGroup.DyadicAtomicDecomp
public import Papers.arxiv_2302_12997.AtomKernels

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Maximal Fejér Operator on `H_{1/2}(G)`: Theorem 1(a) and Corollary 2

Formalizes the off-support `1/2`-atom estimate, the sufficient condition
`\sup_{s \in \mathbb{N}} |A_s| < \infty` for `H_{1/2}(G) \to L_{1/2}(G)` boundedness
(Theorem 1(a)), and Corollary 2 for the subsequences
`2^k`, `2^k + 1`, and `2^k + 2^{\lfloor k/2 \rfloor}` from Baramidze–Persson–Tephnadze
(`arXiv:2302.12997`).
-/

public section

namespace Papers.arxiv_2302_12997

open CantorDyadicGroup Filter Function MeasureTheory Set
open scoped ENNReal NNReal

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem blockPairs_inj_fst {n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ blockPairs n) (hq : q ∈ blockPairs n) (h1 : p.1 = q.1) : p = q := by
  have hp' := mem_blockPairs_iff.mp hp
  have hq' := mem_blockPairs_iff.mp hq
  have hp1 := hp'.1
  have hq1 := hq'.1
  have h2 : p.2 = q.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htb := hq'.2.1 (p.2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hp'.2.2.2] at htb; cases htb
    · have htb := hp'.2.1 (q.2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hq'.2.2.2] at htb; cases htb
  exact Prod.ext h1 h2

private theorem blockPairs_inj_snd {n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ blockPairs n) (hq : q ∈ blockPairs n) (h2 : p.2 = q.2) : p = q := by
  have hp' := mem_blockPairs_iff.mp hp
  have hq' := mem_blockPairs_iff.mp hq
  have hp1 := hp'.1
  have hq1 := hq'.1
  have h1 : p.1 = q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htb := hp'.2.1 (q.1 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases hq'.2.2.1 with h0 | hf
      · omega
      · rw [htb] at hf; cases hf
    · have htb := hq'.2.1 (p.1 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases hp'.2.2.1 with h0 | hf
      · omega
      · rw [htb] at hf; cases hf
  exact Prod.ext h1 h2

private theorem walshFejerMean_atom_zero_eq_zero_of_le (n M : ℕ)
    {a : CantorDyadicGroup → ℝ}
    (hsupp : ∀ t ∉ (dyadicSubgroup M : Set CantorDyadicGroup), a t = 0)
    (hmean : ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), a t ∂haar = 0)
    (hnM : n ≤ 2 ^ M) (z : CantorDyadicGroup) :
    walshFejerMean n a z = 0 := by
  rw [walshFejerMean_def]
  suffices hsum : ∑ k ∈ Finset.range n, walshPartialSum (k + 1) a z = 0 by rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k + 1 ≤ 2 ^ M := (Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hnM
  rw [walshPartialSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < 2 ^ M := (Finset.mem_range.mp hj).trans_le hk_lt
  have hcoeff0 : walshCoeff a j = 0 := by
    rw [walshCoeff_def]
    have hsupp_eq : ∫ t, a t * walsh j t ∂haar =
        ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), a t * walsh j t ∂haar := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      simp [hsupp t ht]
    rw [hsupp_eq, ← dyadicCoset_zero_right M,
      setIntegral_congr_fun (measurableSet_dyadicCoset M 0)
        (fun t ht ↦ by rw [isCosetConst_walsh hj_lt ht]),
      integral_mul_const, dyadicCoset_zero_right, hmean, zero_mul]
  rw [hcoeff0, zero_mul]

private theorem walshFejerMean_atom_zero_sub_le_shell (seq : ℕ → ℕ)
    {M : ℕ} {a : CantorDyadicGroup → ℝ} (ha_int : Integrable a haar)
    (hsupp : ∀ t ∉ (dyadicSubgroup M : Set CantorDyadicGroup), a t = 0)
    (hbdd : ∀ t, |a t| ≤ (2 : ℝ) ^ ((M : ℝ) / (1 / 2 : ℝ)))
    {z : CantorDyadicGroup} (hz : z ∉ (dyadicSubgroup M : Set CantorDyadicGroup))
    {k : ℕ} (hk_gt : 2 ^ M < seq k) :
    ENNReal.ofReal |walshFejerMean (seq k) a z| ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (highBit (seq k) - M)) *
        ∑ u ∈ shellEndpointSet seq (highBit (seq k)),
          (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) := by
  let n := seq k
  let s := highBit n
  have hn1 : 1 ≤ n := by have := Nat.one_le_two_pow (n := M); omega
  have hs_lo : 2 ^ s ≤ n := two_pow_highBit_le (by omega)
  have hs_hi : n < 2 ^ (s + 1) := lt_two_pow_highBit_succ n
  have hMs : M ≤ s := by
    by_contra hlt; push Not at hlt
    have : 2 ^ (s + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2m : (2 : ℝ) ^ ((M : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 * M) := by
    rw [div_div_eq_mul_div, div_one, show (M : ℝ) * 2 = ((2 * M : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hcos_ker : IsCosetConst (s + 1) (fun t ↦ fejerKernel n (z + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_fejerKernel hs_hi.le) (z + t) hh
  have hker_bdd : ∀ t, ‖fejerKernel n (z + t)‖ ≤ (n : ℝ) := fun t ↦ by
    rw [Real.norm_eq_abs, fejerKernel_eq_sum_range, abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ)⁻¹ * |∑ j ∈ Finset.range n, dirichletKernel (j + 1) (z + t)|
        ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, |dirichletKernel (j + 1) (z + t)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, (n : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
          refine (abs_dirichletKernel_le _ _).trans ?_
          exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ n)
      _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            inv_mul_cancel_left₀ (by positivity)]
  have hmean_le : |walshFejerMean n a z| ≤
      (2 : ℝ) ^ (2 * M) *
        ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (z + t)| ∂haar := by
    rw [walshFejerMean_eq_integral ha_int n z]
    have hsupp_int : ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
          a t * fejerKernel n (z + t) ∂haar =
        ∫ t, a t * fejerKernel n (z + t) ∂haar := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      simp [hsupp t ht]
    rw [← hsupp_int]
    calc |∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            a t * fejerKernel n (z + t) ∂haar|
        ≤ ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            |a t * fejerKernel n (z + t)| ∂haar := abs_integral_le_integral_abs
      _ ≤ ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ (2 * M) * |fejerKernel n (z + t)| ∂haar :=
          setIntegral_mono_on
            ((ha_int.bdd_mul hcos_ker.measurable.aestronglyMeasurable
              (Filter.Eventually.of_forall hker_bdd)).norm.integrableOn.congr_fun
              (fun t _ ↦ by simp [Real.norm_eq_abs, mul_comm]) (measurableSet_dyadicSubgroup M))
            (hcos_ker.integrable.norm.const_mul _).integrableOn
            (measurableSet_dyadicSubgroup M) fun t _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2m ▸ hbdd t) (abs_nonneg _)
      _ = (2 : ℝ) ^ (2 * M) * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            |fejerKernel n (z + t)| ∂haar := integral_const_mul _ _
  have hker_sum := setIntegral_dyadicSubgroup_abs_fejerKernel_le_sum_blockPairs (M := M) hn1 z
  have hshell_mem : ∀ p ∈ blockPairs n,
      p.1 ∈ shellEndpointSet seq s ∧ p.2 ∈ shellEndpointSet seq s := fun p hp ↦ by
    have hns : n ∈ shellValues seq s := ⟨⟨k, rfl⟩, hs_lo, hs_hi⟩
    exact ⟨mem_shellEndpointSet_iff.mpr ⟨n, hns, Or.inl (Finset.mem_image_of_mem _ hp)⟩,
      mem_shellEndpointSet_iff.mpr ⟨n, hns, Or.inr (Finset.mem_image_of_mem _ hp)⟩⟩
  let fI : ℕ → ℝ := fun u ↦ atomKernelI M u z
  let fII : ℕ → ℝ := fun u ↦ atomKernelII M u z
  have hblock_dom : ∑ p ∈ blockPairs n,
      ((2 : ℝ) ^ M * ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
          (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
        (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
          (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
        (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
          (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
            dirichletKernel (2 ^ r) (z + t) ∂haar))) ≤
      ∑ u ∈ shellEndpointSet seq s, (fI u + fI u + fII u) := by
    have hterm_le : ∀ p ∈ blockPairs n,
        (2 : ℝ) ^ M * ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
              dirichletKernel (2 ^ r) (z + t) ∂haar)) ≤
          fI p.1 + fI p.2 + fII p.1 := fun p _ ↦ by
      rw [mul_add, mul_add]
      dsimp only [fI, fII]
      refine add_le_add (add_le_add (atomKernelI_def M p.1 z).ge (atomKernelI_def M p.2 z).ge) ?_
      rw [atomKernelII_def]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
        ((integrable_finset_sum_shift (Finset.Icc p.1 p.2) fun r _ ↦
          integrable_dirichlet_shift r z).const_mul _).integrableOn
        ((integrable_finset_sum_shift (Finset.Ico p.1 M) fun r _ ↦
          integrable_dirichlet_shift r z).const_mul _).integrableOn
        (measurableSet_dyadicSubgroup M) fun t ht ↦ ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm0 : ∀ r, M ≤ r → dirichletKernel (2 ^ r) (z + t) = 0 := by
        intro r hMr
        rw [dirichletKernel_two_pow]
        refine ite_eq_right_iff.mpr fun hsub ↦ absurd (mem_dyadicSubgroup_iff.mpr fun i hi ↦ ?_) hz
        have h1 := mem_dyadicSubgroup_iff.mp hsub i (hi.trans_le hMr)
        have h2 := mem_dyadicSubgroup_iff.mp ht i hi
        simp only [CantorDyadicGroup.add_apply, h2, add_zero] at h1
        exact h1
      calc ∑ r ∈ Finset.Icc p.1 p.2, dirichletKernel (2 ^ r) (z + t)
          = (∑ r ∈ Finset.Icc p.1 p.2 with r < M, dirichletKernel (2 ^ r) (z + t)) +
              ∑ r ∈ Finset.Icc p.1 p.2 with ¬r < M, dirichletKernel (2 ^ r) (z + t) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (∑ r ∈ Finset.Ico p.1 M, dirichletKernel (2 ^ r) (z + t)) + 0 :=
            add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun r hr ↦ by
                  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢
                  exact ⟨hr.1.1, hr.2⟩)
                (fun r _ _ ↦ dirichletKernel_two_pow_nonneg r _))
              (le_of_eq (Finset.sum_eq_zero fun r hr ↦
                hterm0 r (by simp only [Finset.mem_filter] at hr; omega)))
        _ = ∑ r ∈ Finset.Ico p.1 M, dirichletKernel (2 ^ r) (z + t) := add_zero _
    calc ∑ p ∈ blockPairs n,
            ((2 : ℝ) ^ M * ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
                  dirichletKernel (2 ^ r) (z + t) ∂haar)))
        ≤ (∑ p ∈ blockPairs n, fI p.1) + (∑ p ∈ blockPairs n, fI p.2) +
            ∑ p ∈ blockPairs n, fII p.1 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hterm_le
      _ ≤ (∑ u ∈ shellEndpointSet seq s, fI u) + (∑ u ∈ shellEndpointSet seq s, fI u) +
            ∑ u ∈ shellEndpointSet seq s, fII u :=
          add_le_add (add_le_add
            (Finset.sum_le_sum_of_injOn Prod.fst (fun p hp q hq h ↦ blockPairs_inj_fst hp hq h)
              (Finset.image_subset_iff.mpr fun p hp ↦ (hshell_mem p hp).1)
              (fun _ _ ↦ le_rfl)
              (fun u _ _ ↦ atomKernelI_nonneg M u z))
            (Finset.sum_le_sum_of_injOn Prod.snd (fun p hp q hq h ↦ blockPairs_inj_snd hp hq h)
              (Finset.image_subset_iff.mpr fun p hp ↦ (hshell_mem p hp).2)
              (fun _ _ ↦ le_rfl)
              (fun u _ _ ↦ atomKernelI_nonneg M u z)))
            (Finset.sum_le_sum_of_injOn Prod.fst (fun p hp q hq h ↦ blockPairs_inj_fst hp hq h)
              (Finset.image_subset_iff.mpr fun p hp ↦ (hshell_mem p hp).1)
              (fun _ _ ↦ le_rfl)
              (fun u _ _ ↦ atomKernelII_nonneg M u z))
      _ = ∑ u ∈ shellEndpointSet seq s, (fI u + fI u + fII u) := by
          simp_rw [Finset.sum_add_distrib]
  have hreal_bound : |walshFejerMean n a z| ≤
      (4 * (2 : ℝ)⁻¹ ^ (s - M)) * ∑ u ∈ shellEndpointSet seq s,
        (atomKernelI M u z + atomKernelI M u z + atomKernelII M u z) := by
    have hinv_le : (2 : ℝ) ^ M * (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ (s - M) := by
      have hn_ge : (2 : ℝ) ^ s ≤ (n : ℝ) := by exact_mod_cast hs_lo
      have hs_eq : s = M + (s - M) := by omega
      calc (2 : ℝ) ^ M * (n : ℝ)⁻¹ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn_ge) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (s - M) := by
            rw [← inv_pow]
            conv_lhs => rw [hs_eq]
            rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hsum_nn : 0 ≤ ∑ p ∈ blockPairs n,
        ((2 : ℝ) ^ M * ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
              dirichletKernel (2 ^ r) (z + t) ∂haar))) :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (add_nonneg (add_nonneg
        (setIntegral_nonneg (measurableSet_dyadicSubgroup M) fun _ _ ↦
          mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg _ _))
        (setIntegral_nonneg (measurableSet_dyadicSubgroup M) fun _ _ ↦
          mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg _ _)))
        (setIntegral_nonneg (measurableSet_dyadicSubgroup M) fun _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦
            dirichletKernel_two_pow_nonneg _ _)))
    calc |walshFejerMean n a z|
        ≤ (2 : ℝ) ^ (2 * M) * (4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n,
            ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
                  dirichletKernel (2 ^ r) (z + t) ∂haar))) :=
          hmean_le.trans (mul_le_mul_of_nonneg_left hker_sum (by positivity))
      _ = (4 * ((2 : ℝ) ^ M * (n : ℝ)⁻¹)) * ∑ p ∈ blockPairs n,
            ((2 : ℝ) ^ M * ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (z + t) ∂haar) +
              (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
                (2 : ℝ) ^ p.1 * ∑ r ∈ Finset.Icc p.1 p.2,
                  dirichletKernel (2 ^ r) (z + t) ∂haar))) := by
          rw [← Finset.mul_sum, two_mul, pow_add]; ring
      _ ≤ (4 * (2 : ℝ)⁻¹ ^ (s - M)) * ∑ u ∈ shellEndpointSet seq s,
            (atomKernelI M u z + atomKernelI M u z + atomKernelII M u z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hblock_dom hsum_nn
            (by positivity)
  have hpref : ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ (s - M)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (s - M)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [Real.mul_rpow (by norm_num) (by positivity),
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))),
      ← Real.rpow_mul (by norm_num), mul_comm ((s - M : ℕ) : ℝ), neg_mul]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal_bound) (by norm_num)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpref,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      by linarith [atomKernelI_nonneg M u z, atomKernelII_nonneg M u z]]
  refine mul_le_mul_of_nonneg_left
    ((ennreal_rpow_half_finset_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)) zero_le
  rw [ENNReal.ofReal_add (by linarith [atomKernelI_nonneg M u z]) (atomKernelII_nonneg M u z),
    ENNReal.ofReal_add (atomKernelI_nonneg M u z) (atomKernelI_nonneg M u z)]
  let xI : ℝ≥0∞ := ENNReal.ofReal (atomKernelI M u z)
  let xII : ℝ≥0∞ := ENNReal.ofReal (atomKernelII M u z)
  calc (xI + xI + xII) ^ (1 / 2 : ℝ)
      ≤ (xI + xI) ^ (1 / 2 : ℝ) + xII ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ ≤ (xI ^ (1 / 2 : ℝ) + xI ^ (1 / 2 : ℝ)) + xII ^ (1 / 2 : ℝ) :=
        add_le_add (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)) le_rfl
    _ = 2 * xI ^ (1 / 2 : ℝ) + xII ^ (1 / 2 : ℝ) := by ring

private theorem lintegral_rpow_restrictedFejerMaximal_atom_zero_compl_le (seq : ℕ → ℕ)
    {R : ℕ} (hR : ∀ s, (shellEndpointSet seq s).card ≤ R)
    {M : ℕ} {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom (1 / 2) a)
    (hsupp : ∀ t ∉ (dyadicSubgroup M : Set CantorDyadicGroup), a t = 0)
    (hmean : ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), a t ∂haar = 0)
    (hbdd : ∀ t, |a t| ≤ (2 : ℝ) ^ ((M : ℝ) / (1 / 2 : ℝ))) :
    ∫⁻ z in (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ,
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) z ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (384 * (R : ℝ)) := by
  let S_compl := (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ
  have hmeas_I : ∀ u, Measurable fun z ↦ ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) :=
    fun u ↦ by
      have hm : Measurable (fun z ↦ atomKernelI M u z) :=
        (isCosetConst_iff_add_dyadicSubgroup.mpr fun z h hh ↦ by
          simp only [atomKernelI_def]; congr 1
          refine setIntegral_congr_fun (measurableSet_dyadicSubgroup M) fun t _ ↦ ?_
          congr 1
          rw [show z + h + t = z + t + h by abel]
          exact isCosetConst_iff_add_dyadicSubgroup.mp
            (isCosetConst_fejerKernel le_rfl) (z + t) hh).measurable
      exact hm.ennreal_ofReal.pow_const _
  have hmeas_II : ∀ u, Measurable fun z ↦ ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ) :=
    fun u ↦ by
      have hm : Measurable (fun z ↦ atomKernelII M u z) :=
        (isCosetConst_iff_add_dyadicSubgroup.mpr fun z h hh ↦ by
          simp only [atomKernelII_def]; congr 1
          refine setIntegral_congr_fun (measurableSet_dyadicSubgroup M) fun t _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrM : r ≤ M := (Finset.mem_Ico.mp hr).2.le
          rw [show z + h + t = z + t + h by abel]
          exact isCosetConst_iff_add_dyadicSubgroup.mp
            (isCosetConst_dirichletKernel le_rfl) (z + t)
            (dyadicSubgroup_antitone hrM hh)).measurable
      exact hm.ennreal_ofReal.pow_const _
  have hpt : ∀ z ∈ S_compl,
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) z ^ (1 / 2 : ℝ) ≤
        ∑' d : ℕ, ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d) *
          ∑ u ∈ shellEndpointSet seq (M + d),
            (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) := fun z hz ↦ by
    have hsup : restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) z ≤
        ⨆ k : ℕ, ENNReal.ofReal |walshFejerMean (seq k) a z| := by
      rw [restrictedFejerMaximal_def]
      refine iSup_le fun k ↦ ?_
      rw [martingaleFejerMean_atom_eq (seq k) ha z]
      exact le_iSup (fun j ↦ ENNReal.ofReal |walshFejerMean (seq j) a z|) k
    have hiSup_rpow : (⨆ k : ℕ, ENNReal.ofReal |walshFejerMean (seq k) a z|) ^ (1 / 2 : ℝ) ≤
        ⨆ k : ℕ, ENNReal.ofReal |walshFejerMean (seq k) a z| ^ (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      refine (ENNReal.rpow_inv_le_iff zero_lt_two).mpr (iSup_le fun k ↦ ?_)
      have hk_le : ENNReal.ofReal |walshFejerMean (seq k) a z| ^ (2 : ℝ)⁻¹ ≤
          ⨆ j : ℕ, ENNReal.ofReal |walshFejerMean (seq j) a z| ^ (2 : ℝ)⁻¹ :=
        le_iSup (fun j ↦ ENNReal.ofReal |walshFejerMean (seq j) a z| ^ (2 : ℝ)⁻¹) k
      exact (ENNReal.rpow_inv_le_iff zero_lt_two).mp hk_le
    refine ((ENNReal.rpow_le_rpow hsup (by norm_num)).trans hiSup_rpow).trans (iSup_le fun k ↦ ?_)
    rcases le_or_gt (seq k) (2 ^ M) with hkM | hkM
    · simp [walshFejerMean_atom_zero_eq_zero_of_le (seq k) M hsupp hmean hkM z]
    · have hshell := walshFejerMean_atom_zero_sub_le_shell seq ha.integrable hsupp hbdd hz hkM
      have hMs : M ≤ highBit (seq k) := by
        by_contra hlt; push Not at hlt
        have := lt_two_pow_highBit_succ (seq k)
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show highBit (seq k) + 1 ≤ M by omega)
        omega
      have hEq : M + (highBit (seq k) - M) = highBit (seq k) := by omega
      have hterm :
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (highBit (seq k) - M)) *
            ∑ u ∈ shellEndpointSet seq (highBit (seq k)),
              (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
                ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (highBit (seq k) - M)) *
            ∑ u ∈ shellEndpointSet seq (M + (highBit (seq k) - M)),
              (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
                ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) := by
        rw [hEq]
      exact (hshell.trans_eq hterm).trans
        (le_tsum (fun d ↦ ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d) *
          ∑ u ∈ shellEndpointSet seq (M + d),
            (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ))) (highBit (seq k) - M))
  refine (setLIntegral_mono (Measurable.tsum fun d ↦
    (Finset.measurable_sum _ fun u _ ↦
      ((hmeas_I u).const_mul 2).add (hmeas_II u)).const_mul _) hpt).trans ?_
  rw [lintegral_tsum fun d ↦
    ((Finset.measurable_sum _ fun u _ ↦
      ((hmeas_I u).const_mul 2).add (hmeas_II u)).const_mul _).aemeasurable]
  have hterm_int : ∀ d : ℕ,
      ∫⁻ z in S_compl, ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d) *
        ∑ u ∈ shellEndpointSet seq (M + d),
          (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) ∂haar ≤
        ENNReal.ofReal (96 * (R : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d) := fun d ↦ by
    have hmeas_sum : Measurable (fun z ↦ ∑ u ∈ shellEndpointSet seq (M + d),
        (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ))) :=
      Finset.measurable_sum _ fun u _ ↦ ((hmeas_I u).const_mul 2).add (hmeas_II u)
    rw [lintegral_const_mul _ hmeas_sum,
      lintegral_finsetSum (shellEndpointSet seq (M + d))
        (f := fun u z ↦ 2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ))
        fun u _ ↦ ((hmeas_I u).const_mul 2).add (hmeas_II u)]
    have hsum_u : ∑ u ∈ shellEndpointSet seq (M + d),
        ∫⁻ z in S_compl, (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) ∂haar ≤
        (R : ℝ≥0∞) * ENNReal.ofReal 48 := by
      calc ∑ u ∈ shellEndpointSet seq (M + d),
              ∫⁻ z in S_compl, (2 * ENNReal.ofReal (atomKernelI M u z) ^ (1 / 2 : ℝ) +
                ENNReal.ofReal (atomKernelII M u z) ^ (1 / 2 : ℝ)) ∂haar
          ≤ ∑ _u ∈ shellEndpointSet seq (M + d), ENNReal.ofReal 48 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [lintegral_add_left ((hmeas_I u).const_mul 2), lintegral_const_mul _ (hmeas_I u)]
            have h1 := mul_le_mul_of_nonneg_left (lintegral_rpow_atomKernelI_le M u)
              (by norm_num : (0 : ℝ≥0∞) ≤ 2)
            have h2 := lintegral_rpow_atomKernelII_le M u
            have h48 : (2 : ℝ≥0∞) * ENNReal.ofReal 16 + ENNReal.ofReal 16 = ENNReal.ofReal 48 := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
            exact (add_le_add h1 h2).trans_eq h48
        _ = ((shellEndpointSet seq (M + d)).card : ℝ≥0∞) * ENNReal.ofReal 48 := by
            simp [nsmul_eq_mul]
        _ ≤ (R : ℝ≥0∞) * ENNReal.ofReal 48 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hR (M + d))) zero_le
    refine (mul_le_mul_of_nonneg_left hsum_u zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (tsum_le_tsum hterm_int).trans ?_
  have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hsumm : Summable fun d : ℕ ↦ 96 * (R : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
  have hinv_le4 : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlt34 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [show (0 : ℝ) ≤ 96 * (R : ℝ) by positivity]

/-- Uniform off-support `L^{1/2}` estimate for `1/2`-atoms. -/
theorem lintegral_rpow_restrictedFejerMaximal_atom_compl_le (seq : ℕ → ℕ)
    {R : ℕ} (hR : ∀ s, (shellEndpointSet seq s).card ≤ R)
    {M : ℕ} {x₀ : CantorDyadicGroup} {a : CantorDyadicGroup → ℝ}
    (_hM : 1 ≤ M) (hmeas : Measurable a)
    (hsupp : ∀ x ∉ dyadicCoset M x₀, a x = 0)
    (hmean : ∫ x in dyadicCoset M x₀, a x ∂haar = 0)
    (hbdd : ∀ x, |a x| ≤ (2 : ℝ) ^ ((M : ℝ) / (1 / 2 : ℝ))) :
    ∫⁻ x in (dyadicCoset M x₀)ᶜ,
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) x ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (384 * (R : ℝ)) := by
  let a₀ : CantorDyadicGroup → ℝ := fun y ↦ a (x₀ + y)
  have ha : IsDyadicHardyAtom (1 / 2) a := Or.inr ⟨M, x₀, hmeas, hsupp, hmean, hbdd⟩
  have hmem_iff : ∀ y, y ∈ (dyadicSubgroup M : Set CantorDyadicGroup) ↔ x₀ + y ∈ dyadicCoset M x₀ :=
    fun y ↦ by
      rw [SetLike.mem_coe, mem_dyadicSubgroup_iff, mem_dyadicCoset_iff]
      refine forall₂_congr fun i _ ↦ ?_
      rw [CantorDyadicGroup.add_apply]
      rcases zmod2_cases (x₀ i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
        simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]
  have hsupp₀ : ∀ y ∉ (dyadicSubgroup M : Set CantorDyadicGroup), a₀ y = 0 := fun y hy ↦
    hsupp (x₀ + y) (fun h ↦ hy ((hmem_iff y).mpr h))
  have hmean₀ : ∫ y in (dyadicSubgroup M : Set CantorDyadicGroup), a₀ y ∂haar = 0 := by
    have h1 : ∫ y in (dyadicSubgroup M : Set CantorDyadicGroup), a₀ y ∂haar =
        ∫ u, (dyadicCoset M x₀).indicator a u ∂haar := by
      rw [← integral_indicator (measurableSet_dyadicSubgroup M),
        ← integral_add_left_eq_self (fun u ↦ (dyadicCoset M x₀).indicator a u) x₀]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ (dyadicSubgroup M : Set CantorDyadicGroup)
      · rw [indicator_of_mem hy, indicator_of_mem ((hmem_iff y).mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h ↦ hy ((hmem_iff y).mpr h))]
    rw [h1, integral_indicator (measurableSet_dyadicCoset M x₀), hmean]
  have ha₀ : IsDyadicHardyAtom (1 / 2) a₀ :=
    Or.inr ⟨M, 0, hmeas.comp (measurable_const_add x₀),
      by simpa [dyadicCoset_zero_right] using hsupp₀,
      by simpa [dyadicCoset_zero_right] using hmean₀, fun y ↦ hbdd (x₀ + y)⟩
  have hshift : ∀ z,
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) (x₀ + z) =
        restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a₀ y) z := fun z ↦ by
    rw [restrictedFejerMaximal_def, restrictedFejerMaximal_def]
    refine iSup_congr fun k ↦ ?_
    rw [martingaleFejerMean_atom_eq (seq k) ha (x₀ + z),
      martingaleFejerMean_atom_eq (seq k) ha₀ z,
      walshFejerMean_eq_integral ha.integrable (seq k) (x₀ + z),
      walshFejerMean_eq_integral ha₀.integrable (seq k) z,
      ← integral_add_left_eq_self (fun t ↦ a t * fejerKernel (seq k) (x₀ + z + t)) x₀]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hadd_eq : x₀ + z + (x₀ + t) = z + t := by
      ext i; simp only [CantorDyadicGroup.add_apply]
      rcases zmod2_cases (x₀ i) with hx | hx <;> rcases zmod2_cases (z i) with hz' | hz' <;>
        rcases zmod2_cases (t i) with ht' | ht' <;>
        simp [hx, hz', ht', show (1 : ZMod 2) + 1 = 0 by decide]
    dsimp only; rw [hadd_eq]
  have hpre : (fun y ↦ x₀ + y) ⁻¹' (dyadicCoset M x₀)ᶜ =
      (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ := by
    ext y; simp [hmem_iff y]
  have hmp : MeasurePreserving (fun y : CantorDyadicGroup ↦ x₀ + y) haar haar :=
    measurePreserving_add_left haar x₀
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x₀)
    (fun x ↦ restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) x ^ (1 / 2 : ℝ))
    (dyadicCoset M x₀)ᶜ, hpre]
  simp_rw [hshift]
  exact lintegral_rpow_restrictedFejerMaximal_atom_zero_compl_le seq hR ha₀ hsupp₀ hmean₀
    (fun y ↦ hbdd (x₀ + y))

/-! ### 4. Main Boundedness Theorem (Theorem 1(a)) and Corollary 2 -/

/-- **Theorem 1(a)**: If `{n_k : k ≥ 0}` is a sequence of positive integers
whose dyadic shell endpoint sets `A_s` satisfy `sup_{s ∈ ℕ} |A_s| ≤ R < ∞`, then the restricted
maximal Walsh–Fejér operator `\widetilde{\sigma}^{\ast,\nabla}` is bounded from `H_{1/2}(G)` to
`L_{1/2}(G)`:
`∫⁻ x, (\widetilde{\sigma}^{\ast,\nabla} F(x))^{1/2} dμ(x) ≤ C_R ‖F‖_{H_{1/2}}^{1/2}`. -/
theorem lintegral_rpow_restrictedFejerMaximal_le {seq : ℕ → ℕ}
    {R : ℕ} (hR : ∀ s, (shellEndpointSet seq s).card ≤ R)
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy (1 / 2) F) :
    ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) + 384 * (R : ℝ)) *
        (2 * (9 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
        eDyadicHardyQuasiNorm (1 / 2) F := by
  refine lintegral_rpow_le_of_isDyadicHardyAtom (by norm_num) (by norm_num)
    (funext fun x ↦ by simp [restrictedFejerMaximal_zero, ENNReal.zero_rpow_of_pos])
    (measurable_restrictedFejerMaximal_atom seq)
    (restrictedFejerMaximal_sublinear seq)
    (by norm_num) (by positivity)
    (fun {_} ha {_} hbdd x ↦ restrictedFejerMaximal_atom_le seq ha hbdd x)
    (fun {_} {_} {_} hM hmeas hsupp hmean hbdd ↦
      lintegral_rpow_restrictedFejerMaximal_atom_compl_le seq hR hM hmeas hsupp hmean hbdd)
    hF

/-- **Corollary 2 (part 1)**: The restricted maximal operator
`\widetilde{\sigma}_1^{\ast,\nabla} F = \sup_{k \in \mathbb{N}} |\sigma_{2^k} F|` is bounded
from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem lintegral_rpow_restrictedFejerMaximal_seqTwoPow_le
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy (1 / 2) F) :
    ∫⁻ x, restrictedFejerMaximal seqTwoPow F x ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) + 384 * (1 : ℝ)) *
        (2 * (9 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
        eDyadicHardyQuasiNorm (1 / 2) F := by
  simpa using lintegral_rpow_restrictedFejerMaximal_le
    (fun s ↦ (card_shellEndpointSet_seqTwoPow s).le) hF

/-- **Corollary 2 (part 2)**: The restricted maximal operator
`\widetilde{\sigma}_2^{\ast,\nabla} F = \sup_{k \in \mathbb{N}} |\sigma_{2^k + 1} F|` is bounded
from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem lintegral_rpow_restrictedFejerMaximal_seqTwoPowAddOne_le
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy (1 / 2) F) :
    ∫⁻ x, restrictedFejerMaximal seqTwoPowAddOne F x ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) + 384 * (2 : ℝ)) *
        (2 * (9 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
        eDyadicHardyQuasiNorm (1 / 2) F := by
  simpa using lintegral_rpow_restrictedFejerMaximal_le card_shellEndpointSet_seqTwoPowAddOne hF

/-- **Corollary 2 (part 3)**: The restricted maximal operator
`\widetilde{\sigma}_3^{\ast,\nabla} F = \sup_{k} |\sigma_{2^k + 2^{\lfloor k/2 \rfloor}} F|`
is bounded from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem lintegral_rpow_restrictedFejerMaximal_seqTwoPowAddHalf_le
    {F : ℕ → CantorDyadicGroup → ℝ} (hF : MemDyadicHardy (1 / 2) F) :
    ∫⁻ x, restrictedFejerMaximal seqTwoPowAddHalf F x ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) + 384 * (2 : ℝ)) *
        (2 * (9 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
        eDyadicHardyQuasiNorm (1 / 2) F := by
  simpa using lintegral_rpow_restrictedFejerMaximal_le card_shellEndpointSet_seqTwoPowAddHalf hF

/-- Unconditional non-degenerate joint witness for Theorem 1(a):
`seqTwoPowAddOne` has uniformly bounded shell endpoint sets (`|A_s| ≤ 2`), and the non-zero,
non-constant martingale `F_n = S_{2^n}(w_1)` lies in `H_{1/2}(G)` with
`0 < eDyadicHardyQuasiNorm (1 / 2) F`. -/
theorem nonvacuity_theorem1a :
    ∃ (seq : ℕ → ℕ) (F : ℕ → CantorDyadicGroup → ℝ),
      (∀ k, 1 ≤ seq k) ∧ (∀ s, (shellEndpointSet seq s).card ≤ 2) ∧
        MemDyadicHardy (1 / 2) F ∧ F 1 0 ≠ F 1 (basisElem 0) ∧
        0 < eDyadicHardyQuasiNorm (1 / 2) F := by
  let F : ℕ → CantorDyadicGroup → ℝ := fun n x ↦ walshPartialSum (2 ^ n) (walsh 1) x
  have hmart : IsDyadicMartingale F :=
    isDyadicMartingale_walshPartialSum_two_pow (integrable_walsh 1)
  have hF0 : ∀ x, F 0 x = 0 := fun x ↦ by
    simp [F, walshPartialSum_def, walshCoeff_walsh]
  have hF_succ : ∀ {n : ℕ}, 1 ≤ n → ∀ x, F n x = walsh 1 x := fun {n} hn x ↦ by
    have hlt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    dsimp only [F]
    rw [walshPartialSum_def]
    simp_rw [walshCoeff_walsh]
    simp [Finset.mem_range.mpr hlt]
  have hmax : ∀ x, dyadicMaximal F x = 1 := fun x ↦ by
    rw [dyadicMaximal_def]
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [hF0 x]
      · rw [hF_succ (Nat.pos_of_ne_zero hn) x, abs_walsh, ENNReal.ofReal_one]
    · have h1 := le_iSup (fun n ↦ ENNReal.ofReal |F n x|) 1
      rwa [hF_succ le_rfl x, abs_walsh, ENNReal.ofReal_one] at h1
  have hnorm : eDyadicHardyQuasiNorm (1 / 2) F = 1 := by
    simp [eDyadicHardyQuasiNorm_def, hmax]
  refine ⟨seqTwoPowAddOne, F, fun k ↦ by simp [seqTwoPowAddOne_def],
    card_shellEndpointSet_seqTwoPowAddOne, ⟨hmart, by rw [hnorm]; exact ENNReal.one_lt_top⟩, ?_,
    by rw [hnorm]; exact zero_lt_one⟩
  rw [hF_succ le_rfl 0, hF_succ le_rfl (basisElem 0), walsh_apply_zero,
    show (1 : ℕ) = 2 ^ 0 by rfl, walsh_two_pow, basisElem_apply]
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  simp [hv1]
  norm_num

end Papers.arxiv_2302_12997
