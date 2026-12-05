module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcheng Li, "Characterizing the ambiguity
   in topological entanglement entropy", arXiv:2311.17569 (v1),
   https://arxiv.org/abs/2311.17569. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17569.Defs
public import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal

/-!
# Closed Entanglement Boundaries: Sphere and Torus Cylinder Entanglement Entropy

This module formalizes the boundary-defect entanglement entropy calculations for closed
entanglement boundaries (EBs) on the sphere and torus under standard Lean axioms.

## Main declarations

- `BoundaryFusionRing.sum_multiFusion_mul_configWeight`,
  `BoundaryFusionRing.sum_channelProb_eq_one`,
  `BoundaryFusionRing.sum_negMulLog_channelProb`.
- `sphereReducedDensityMatrix`, `sphereReducedDensityMatrix_isDensityMatrix`,
  `sphereReducedDensityMatrix_vonNeumannEntropy`, `sphere_tee_independent_of_gbc`,
  `sphereUnconstrainedDensityMatrix`, `sphereUnconstrainedDensityMatrix_isDensityMatrix`,
  `sphereUnconstrainedDensityMatrix_vonNeumannEntropy`.
- `TorusSectorChannel`, `torusSectorNorm`, `sum_torusSector_weight`, `torusSectorProb`,
  `torusSectorDensityMatrix`, `torusSectorDensityMatrix_isDensityMatrix`,
  `torusSectorDensityMatrix_vonNeumannEntropy`.
- `TorusTotalChannel`, `torusSuperpositionDensityMatrix`,
  `torusSuperpositionDensityMatrix_isDensityMatrix`,
  `torusSuperpositionDensityMatrix_vonNeumannEntropy`.

## Source correspondence

Corresponds to `draft006.tex` (`arXiv:2311.17569v1`):
- Appendix C (`\label{appd:calculate}`, Eqs. (C.1)–(C.2)):
  `BoundaryFusionRing.sum_multiFusion_mul_configWeight`,
  `BoundaryFusionRing.sum_negMulLog_channelProb`.
- Section 3.1 (`\label{subsec:sphere}`, Eqs. (3.7)–(3.9)):
  `sphereReducedDensityMatrix`, `sphereReducedDensityMatrix_isDensityMatrix`,
  `sphereReducedDensityMatrix_vonNeumannEntropy`, `sphere_tee_independent_of_gbc`,
  `sphereUnconstrainedDensityMatrix_vonNeumannEntropy`.
- Section 3.2 (`\label{subsec:torus}`, Eqs. (3.10)–(3.19)):
  `TorusSectorChannel`, `torusSectorNorm`, `sum_torusSector_weight`,
  `torusSectorDensityMatrix`, `torusSectorDensityMatrix_vonNeumannEntropy`,
  `torusSuperpositionDensityMatrix`, `torusSuperpositionDensityMatrix_vonNeumannEntropy`.

## Mathematical conventions

1. In `draft006.tex` Eq. (C.2) (line 804), the Shannon entropy is written without the overall
   minus sign (`∑ p ln p = n ∑ ... + ln(D / d_a)`); `BoundaryFusionRing.sum_negMulLog_channelProb`
   records the negated von Neumann entropy expression `-∑ p ln p` for `2 ≤ n` (for `n = 1` in a
   non-Abelian fusion ring with `d_a ≠ 1`, `p = 1` gives entropy `0`).
2. In `draft006.tex` Eq. (3.19) (line 435), the classical superposition contribution is written
   `+ ∑_α |ψ_α|^2 ln |ψ_α|^2`; the von Neumann entropy `-Tr(ρ ln ρ)` has `- ∑_α |ψ_α|^2 ln |ψ_α|^2`
   (i.e. `+ ∑_α Real.negMulLog (‖ψ α‖ ^ 2) ≥ 0`), formalized in
   `torusSuperpositionDensityMatrix_vonNeumannEntropy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17569

open CategoryTheory

/-! ### Appendix C: Multi-Anyon Partition Function and Shannon Entropy Identities -/

namespace BoundaryFusionRing

section AppendixC

variable {J : Type*} [Fintype J] [DecidableEq J] (B : BoundaryFusionRing J)

/-- Inductive partition-function identity `∑_{∏ x_i = a} d_{x_1} ⋯ d_{x_n} = d_a D^{n-1}`. -/
theorem sum_multiFusion_mul_configWeight {n : ℕ} (hn : 1 ≤ n) (a : J) :
    ∑ x : Fin n → J, (B.multiFusion x a : ℝ) * B.configWeight x =
      B.qdim a * B.totalWeight ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  induction m generalizing a with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) J).symm, Finset.sum_eq_single a]
    · rw [B.multiFusion_one, B.configWeight_one]
      simp
    · intro y _ hy
      rw [B.multiFusion_one, B.configWeight_one]
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ a)).elim
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 2) ↦ J), Fintype.sum_prod_type]
    have hterm :
        ∀ (z : J) (y : Fin (m + 1) → J),
          (B.multiFusion (Fin.snocEquiv (fun _ ↦ J) (z, y)) a : ℝ) *
              B.configWeight (Fin.snocEquiv (fun _ ↦ J) (z, y)) =
            B.qdim z * ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
              ((B.multiFusion y c : ℝ) * B.configWeight y) := by
      intro z y
      have hsnoc : Fin.snocEquiv (fun _ : Fin (m + 2) ↦ J) (z, y) = Fin.snoc y z := rfl
      rw [hsnoc, B.multiFusion_succ, B.configWeight_succ, Fin.init_snoc, Fin.snoc_last,
        Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Nat.cast_mul, B.fusion_frobenius_right c z a]
      ring
    simp_rw [hterm]
    calc ∑ z : J, ∑ y : Fin (m + 1) → J,
            B.qdim z * ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
              ((B.multiFusion y c : ℝ) * B.configWeight y)
        = ∑ z : J, B.qdim z * ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
            ∑ y : Fin (m + 1) → J, (B.multiFusion y c : ℝ) * B.configWeight y := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg (B.qdim z * ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
          rw [← Finset.mul_sum]
      _ = ∑ z : J, B.qdim z *
            (∑ c : J, (B.fusion (B.dual z) a c : ℝ) * B.qdim c) * B.totalWeight ^ m := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hinner :
              ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
                  ∑ y : Fin (m + 1) → J, (B.multiFusion y c : ℝ) * B.configWeight y =
                ∑ c : J, (B.fusion (B.dual z) a c : ℝ) * (B.qdim c * B.totalWeight ^ m) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [ih c (Nat.succ_pos m)]
          rw [hinner, mul_assoc]
          refine congrArg (B.qdim z * ·) ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ z : J, B.qdim z ^ 2) * B.qdim a * B.totalWeight ^ m := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [B.sum_fusion_dual_mul_qdim z a]
          ring
      _ = B.qdim a * B.totalWeight ^ (m + 1) := by
          rw [← B.totalWeight_def, pow_succ]
          ring

/-- Total probability across all fusion channels of `n` boundary anyons fusing to `a` is `1`. -/
theorem sum_channelProb_eq_one {n : ℕ} (hn : 1 ≤ n) (a : J) :
    ∑ ch : B.FusionChannel n a, B.channelProb n a ch = 1 := by
  have hden : B.qdim a * B.totalWeight ^ (n - 1) ≠ 0 :=
    mul_ne_zero (B.qdim_ne_zero a) (pow_ne_zero _ B.totalWeight_ne_zero)
  simp_rw [B.channelProb_def]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, B.sum_multiFusion_mul_configWeight hn a, div_self hden]

private lemma sum_multiFusion_mul_qdim :
    ∀ {m : ℕ} (y : Fin m → J),
      ∑ c : J, (B.multiFusion y c : ℝ) * B.qdim c = B.configWeight y
  | 0, _ => by
    rw [Finset.sum_eq_single B.unit]
    · simp [B.qdim_unit]
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | m + 1, y => by
    simp only [B.multiFusion_succ, B.configWeight_succ, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        ∀ c : J,
          ∑ d : J, (B.multiFusion (Fin.init y) c : ℝ) *
              (B.fusion c (y (Fin.last m)) d : ℝ) * B.qdim d =
            ((B.multiFusion (Fin.init y) c : ℝ) * B.qdim c) * B.qdim (y (Fin.last m)) := by
      intro c
      calc ∑ d : J, (B.multiFusion (Fin.init y) c : ℝ) *
              (B.fusion c (y (Fin.last m)) d : ℝ) * B.qdim d
          = (B.multiFusion (Fin.init y) c : ℝ) *
              ∑ d : J, (B.fusion c (y (Fin.last m)) d : ℝ) * B.qdim d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
        _ = (B.multiFusion (Fin.init y) c : ℝ) * (B.qdim c * B.qdim (y (Fin.last m))) := by
            rw [← B.qdim_mul c (y (Fin.last m))]
        _ = ((B.multiFusion (Fin.init y) c : ℝ) * B.qdim c) * B.qdim (y (Fin.last m)) := by
            ring
    simp_rw [hinner, ← Finset.sum_mul, sum_multiFusion_mul_qdim (Fin.init y)]

private lemma sum_configWeight_sq :
    ∀ m : ℕ, ∑ y : Fin m → J, B.configWeight y ^ 2 = B.totalWeight ^ m
  | 0 => by simp
  | m + 1 => by
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 1) ↦ J), Fintype.sum_prod_type]
    have hterm :
        ∀ (z : J) (w : Fin m → J),
          B.configWeight (Fin.snocEquiv (fun _ ↦ J) (z, w)) ^ 2 =
            B.qdim z ^ 2 * B.configWeight w ^ 2 := by
      intro z w
      have hsnoc : Fin.snocEquiv (fun _ : Fin (m + 1) ↦ J) (z, w) = Fin.snoc w z := rfl
      rw [hsnoc, B.configWeight_succ, Fin.init_snoc, Fin.snoc_last, mul_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_configWeight_sq m, ← Finset.sum_mul,
      ← B.totalWeight_def, pow_succ']

private lemma sum_configWeight_sq_mul_log_site {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∑ y : Fin m → J, B.configWeight y ^ 2 * Real.log (B.qdim (y j)) =
      (∑ z : J, B.qdim z ^ 2 * Real.log (B.qdim z)) * B.totalWeight ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) ↦ J) j
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm :
      ∀ (z : J) (w : Fin r → J),
        B.configWeight (e (z, w)) ^ 2 * Real.log (B.qdim (e (z, w) j)) =
          (B.qdim z ^ 2 * Real.log (B.qdim z)) * B.configWeight w ^ 2 := by
    intro z w
    have hj : e (z, w) j = z :=
      Fin.insertNth_apply_same (α := fun _ : Fin (r + 1) ↦ J) j z w
    have hcw : B.configWeight (e (z, w)) = B.qdim z * B.configWeight w := by
      simp only [B.configWeight_def, e]
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hj, hcw, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum, B.sum_configWeight_sq r, ← Finset.sum_mul]

private lemma sum_multiFusion_mul_configWeight_mul_log_qdim {n : ℕ} (hn : 2 ≤ n) (a : J)
    (i : Fin n) :
    ∑ x : Fin n → J, (B.multiFusion x a : ℝ) * B.configWeight x * Real.log (B.qdim (x i)) =
      (∑ z : J, B.qdim z ^ 2 * Real.log (B.qdim z)) * B.qdim a * B.totalWeight ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  rw [show m.succ - 2 = m - 1 by omega]
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 1) ↦ J), Fintype.sum_prod_type]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Finset.sum_comm]
    have hinner :
        ∀ (y : Fin m → J) (z : J),
          (B.multiFusion (Fin.snocEquiv (fun _ ↦ J) (z, y)) a : ℝ) *
              B.configWeight (Fin.snocEquiv (fun _ ↦ J) (z, y)) *
              Real.log (B.qdim (Fin.snocEquiv (fun _ ↦ J) (z, y) j.castSucc)) =
            B.configWeight y * Real.log (B.qdim (y j)) *
              ∑ c : J, (B.multiFusion y c : ℝ) * ((B.fusion a (B.dual c) z : ℝ) * B.qdim z) := by
      intro y z
      have hsnoc : Fin.snocEquiv (fun _ : Fin (m + 1) ↦ J) (z, y) = Fin.snoc y z := rfl
      rw [hsnoc, B.multiFusion_succ, B.configWeight_succ, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Nat.cast_mul, B.fusion_frobenius_left c z a]
      ring
    simp_rw [hinner]
    have hy_sum :
        ∀ y : Fin m → J,
          ∑ z : J, B.configWeight y * Real.log (B.qdim (y j)) *
              ∑ c : J, (B.multiFusion y c : ℝ) * ((B.fusion a (B.dual c) z : ℝ) * B.qdim z) =
            B.qdim a * (B.configWeight y ^ 2 * Real.log (B.qdim (y j))) := by
      intro y
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hc_sum :
          ∀ c : J,
            ∑ z : J, (B.multiFusion y c : ℝ) * ((B.fusion a (B.dual c) z : ℝ) * B.qdim z) =
              B.qdim a * ((B.multiFusion y c : ℝ) * B.qdim c) := by
        intro c
        rw [← Finset.mul_sum, ← B.qdim_mul a (B.dual c), B.qdim_dual c]
        ring
      simp_rw [hc_sum, ← Finset.mul_sum, B.sum_multiFusion_mul_qdim y]
      ring
    simp_rw [hy_sum, ← Finset.mul_sum, B.sum_configWeight_sq_mul_log_site hm j]
    ring
  · have hinner :
        ∀ (z : J) (y : Fin m → J),
          (B.multiFusion (Fin.snocEquiv (fun _ ↦ J) (z, y)) a : ℝ) *
              B.configWeight (Fin.snocEquiv (fun _ ↦ J) (z, y)) *
              Real.log (B.qdim (Fin.snocEquiv (fun _ ↦ J) (z, y) (Fin.last m))) =
            (B.qdim z * Real.log (B.qdim z)) *
              ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
                ((B.multiFusion y c : ℝ) * B.configWeight y) := by
      intro z y
      have hsnoc : Fin.snocEquiv (fun _ : Fin (m + 1) ↦ J) (z, y) = Fin.snoc y z := rfl
      rw [hsnoc, B.multiFusion_succ, B.configWeight_succ, Fin.init_snoc, Fin.snoc_last,
        Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Nat.cast_mul, B.fusion_frobenius_right c z a]
      ring
    simp_rw [hinner]
    have hz_sum :
        ∀ z : J,
          ∑ y : Fin m → J, (B.qdim z * Real.log (B.qdim z)) *
              ∑ c : J, (B.fusion (B.dual z) a c : ℝ) *
                ((B.multiFusion y c : ℝ) * B.configWeight y) =
            (B.qdim z ^ 2 * Real.log (B.qdim z)) * (B.qdim a * B.totalWeight ^ (m - 1)) := by
      intro z
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hc_sum :
          ∀ c : J,
            ∑ y : Fin m → J, (B.fusion (B.dual z) a c : ℝ) *
                ((B.multiFusion y c : ℝ) * B.configWeight y) =
              ((B.fusion (B.dual z) a c : ℝ) * B.qdim c) * B.totalWeight ^ (m - 1) := by
        intro c
        rw [← Finset.mul_sum, B.sum_multiFusion_mul_configWeight hm c]
        ring
      simp_rw [hc_sum, ← Finset.sum_mul, B.sum_fusion_dual_mul_qdim z a]
      ring
    simp_rw [hz_sum, ← Finset.sum_mul]
    ring

/-- Closed-form Shannon / von Neumann entropy sum over fusion channels for `2 ≤ n`. -/
theorem sum_negMulLog_channelProb {n : ℕ} (hn : 2 ≤ n) (a : J) :
    ∑ ch : B.FusionChannel n a, Real.negMulLog (B.channelProb n a ch) =
      -(n : ℝ) * (∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)) -
        Real.log (B.totalWeight / B.qdim a) := by
  have hn1 : 1 ≤ n := by omega
  have hden_pos : 0 < B.qdim a * B.totalWeight ^ (n - 1) :=
    mul_pos (B.qdim_pos a) (pow_pos B.totalWeight_pos _)
  have hden_ne : B.qdim a * B.totalWeight ^ (n - 1) ≠ 0 := hden_pos.ne'
  have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
  have hlog_ch :
      ∀ ch : B.FusionChannel n a,
        Real.negMulLog (B.channelProb n a ch) =
          -(∑ i : Fin n, B.channelProb n a ch * Real.log (B.qdim (ch.1 i))) +
            B.channelProb n a ch *
              (Real.log (B.qdim a) + ((n - 1 : ℕ) : ℝ) * Real.log B.totalWeight) := by
    intro ch
    have hlogp :
        Real.log (B.channelProb n a ch) =
          (∑ i : Fin n, Real.log (B.qdim (ch.1 i))) -
            (Real.log (B.qdim a) + ((n - 1 : ℕ) : ℝ) * Real.log B.totalWeight) := by
      rw [B.channelProb_def, Real.log_div (B.configWeight_pos ch.1).ne' hden_ne,
        Real.log_mul (B.qdim_ne_zero a) (pow_ne_zero _ B.totalWeight_ne_zero),
        Real.log_pow, B.configWeight_def,
        Real.log_prod (fun i _ ↦ B.qdim_ne_zero (ch.1 i))]
    rw [hneg, hlogp, neg_mul, mul_sub, Finset.mul_sum]
    ring
  simp_rw [hlog_ch, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    B.sum_channelProb_eq_one hn1 a, one_mul]
  rw [Finset.sum_comm]
  have hsite :
      ∀ i : Fin n,
        ∑ ch : B.FusionChannel n a, B.channelProb n a ch * Real.log (B.qdim (ch.1 i)) =
          (∑ z : J, B.qdim z ^ 2 * Real.log (B.qdim z)) / B.totalWeight := by
    intro i
    simp_rw [B.channelProb_def]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrewrite :
        ∀ x : Fin n → J,
          (B.multiFusion x a : ℝ) * (B.configWeight x / (B.qdim a * B.totalWeight ^ (n - 1)) *
              Real.log (B.qdim (x i))) =
            ((B.multiFusion x a : ℝ) * B.configWeight x * Real.log (B.qdim (x i))) /
              (B.qdim a * B.totalWeight ^ (n - 1)) := fun x ↦ by ring
    simp_rw [hrewrite, ← Finset.sum_div, B.sum_multiFusion_mul_configWeight_mul_log_qdim hn a i]
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ]
    have ha0 : B.qdim a ≠ 0 := B.qdim_ne_zero a
    have hD2 : B.totalWeight ^ (n - 2) ≠ 0 := pow_ne_zero _ B.totalWeight_ne_zero
    have hD : B.totalWeight ≠ 0 := B.totalWeight_ne_zero
    field_simp [ha0, hD2, hD]
  simp_rw [hsite]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_q : ∑ z : J, B.qdim z ^ 2 / B.totalWeight = 1 := by
    rw [← Finset.sum_div, ← B.totalWeight_def, div_self B.totalWeight_ne_zero]
  have hlog_split :
      ∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight) =
        (∑ z : J, B.qdim z ^ 2 * Real.log (B.qdim z)) / B.totalWeight - Real.log B.totalWeight := by
    have hterm :
        ∀ x : J,
          (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight) =
            (B.qdim x ^ 2 * Real.log (B.qdim x)) / B.totalWeight -
              (B.qdim x ^ 2 / B.totalWeight) * Real.log B.totalWeight := fun x ↦ by
      rw [Real.log_div (B.qdim_ne_zero x) B.totalWeight_ne_zero]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_q, one_mul]
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
  rw [hlog_split, Real.log_div B.totalWeight_ne_zero (B.qdim_ne_zero a), hn_sub]
  ring

end AppendixC

end BoundaryFusionRing

/-! ### Diagonal Complex Density-Matrix Helpers -/

section DiagonalComplex

private lemma isDensityMatrix_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).IsDensityMatrix ↔ (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 1 :=
  Matrix.isDensityMatrix_diagonal_iff (𝕜 := ℂ) (d := d)

private lemma vonNeumannEntropy_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) :=
  Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) d

end DiagonalComplex

/-! ### Section 3.1: Ground State on a Sphere -/

section Sphere

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Reduced density matrix of a disk subsystem bounded by a single closed entanglement boundary
of length `n` with boundary fusion ring `B`. -/
def sphereReducedDensityMatrix (B : BoundaryFusionRing J) (n : ℕ) :
    Matrix (B.FusionChannel n B.unit) (B.FusionChannel n B.unit) ℂ :=
  Matrix.diagonal fun ch ↦ (B.channelProb n B.unit ch : ℂ)

lemma sphereReducedDensityMatrix_def (B : BoundaryFusionRing J) (n : ℕ) :
    sphereReducedDensityMatrix B n = Matrix.diagonal fun ch ↦ (B.channelProb n B.unit ch : ℂ) := by
  simp [sphereReducedDensityMatrix]

@[simp] theorem sphereReducedDensityMatrix_apply (B : BoundaryFusionRing J) (n : ℕ)
    (ch₁ ch₂ : B.FusionChannel n B.unit) :
    sphereReducedDensityMatrix B n ch₁ ch₂ =
      if ch₁ = ch₂ then (B.channelProb n B.unit ch₁ : ℂ) else 0 := by
  simp [sphereReducedDensityMatrix_def, Matrix.diagonal_apply]

/-- For `1 ≤ n`, `sphereReducedDensityMatrix B n` is a density matrix. -/
theorem sphereReducedDensityMatrix_isDensityMatrix (B : BoundaryFusionRing J) {n : ℕ}
    (hn : 1 ≤ n) : (sphereReducedDensityMatrix B n).IsDensityMatrix := by
  rw [sphereReducedDensityMatrix_def, isDensityMatrix_diagonal_ofReal]
  exact ⟨fun ch ↦ (B.channelProb_pos n B.unit ch).le, B.sum_channelProb_eq_one hn B.unit⟩

/-- Von Neumann entropy of the sphere reduced density matrix for `2 ≤ n`, exhibiting the
area-law term and the topological entanglement entropy `-Real.log B.totalWeight`. -/
theorem sphereReducedDensityMatrix_vonNeumannEntropy (B : BoundaryFusionRing J) {n : ℕ}
    (hn : 2 ≤ n) :
    (sphereReducedDensityMatrix B n).vonNeumannEntropy =
      -(n : ℝ) * (∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)) -
        Real.log B.totalWeight := by
  rw [sphereReducedDensityMatrix_def, vonNeumannEntropy_diagonal_ofReal,
    B.sum_negMulLog_channelProb hn B.unit, B.qdim_unit, div_one]

/-- Topological entanglement entropy on a sphere is independent of the choice of gapped boundary
condition on the entanglement cut because `D_bdry = √D_bulk`. -/
theorem sphere_tee_independent_of_gbc
    {I J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype J₁] [DecidableEq J₁]
    [Fintype J₂] [DecidableEq J₂]
    {M : ModularFusionRing I} {B₁ : BoundaryFusionRing J₁} {B₂ : BoundaryFusionRing J₂}
    (G₁ : GappedBoundaryCond M B₁) (G₂ : GappedBoundaryCond M B₂) :
    Real.log B₁.totalWeight = Real.log B₂.totalWeight := by
  rw [G₁.totalWeight_eq_sqrt_globalDim, G₂.totalWeight_eq_sqrt_globalDim]

/-- Product-state probability `∏_i (d_{x_i}^2 / D)` without the total-charge fusion constraint. -/
def sphereUnconstrainedProb (B : BoundaryFusionRing J) {n : ℕ} (x : Fin n → J) : ℝ :=
  ∏ i : Fin n, (B.qdim (x i) ^ 2 / B.totalWeight)

lemma sphereUnconstrainedProb_def (B : BoundaryFusionRing J) {n : ℕ} (x : Fin n → J) :
    sphereUnconstrainedProb B x = ∏ i : Fin n, (B.qdim (x i) ^ 2 / B.totalWeight) := by
  simp [sphereUnconstrainedProb]

theorem sphereUnconstrainedProb_pos (B : BoundaryFusionRing J) {n : ℕ} (x : Fin n → J) :
    0 < sphereUnconstrainedProb B x := by
  rw [sphereUnconstrainedProb_def]
  exact Finset.prod_pos fun i _ ↦ div_pos (sq_pos_of_pos (B.qdim_pos (x i))) B.totalWeight_pos

theorem sum_sphereUnconstrainedProb_eq_one (B : BoundaryFusionRing J) (n : ℕ) :
    ∑ x : Fin n → J, sphereUnconstrainedProb B x = 1 := by
  simp_rw [sphereUnconstrainedProb_def]
  rw [← Fintype.prod_sum (fun _ : Fin n ↦ fun z : J ↦ B.qdim z ^ 2 / B.totalWeight)]
  have hsum : ∑ z : J, B.qdim z ^ 2 / B.totalWeight = 1 := by
    rw [← Finset.sum_div, ← B.totalWeight_def, div_self B.totalWeight_ne_zero]
  simp [hsum]

/-- Unconstrained product density matrix on `Fin n → J` with independent site weights
`d_{x_i}^2 / D`. -/
def sphereUnconstrainedDensityMatrix (B : BoundaryFusionRing J) (n : ℕ) :
    Matrix (Fin n → J) (Fin n → J) ℂ :=
  Matrix.diagonal fun x ↦ (sphereUnconstrainedProb B x : ℂ)

lemma sphereUnconstrainedDensityMatrix_def (B : BoundaryFusionRing J) (n : ℕ) :
    sphereUnconstrainedDensityMatrix B n =
      Matrix.diagonal fun x ↦ (sphereUnconstrainedProb B x : ℂ) := by
  simp [sphereUnconstrainedDensityMatrix]

@[simp] theorem sphereUnconstrainedDensityMatrix_apply (B : BoundaryFusionRing J) (n : ℕ)
    (x y : Fin n → J) :
    sphereUnconstrainedDensityMatrix B n x y =
      if x = y then (sphereUnconstrainedProb B x : ℂ) else 0 := by
  simp [sphereUnconstrainedDensityMatrix_def, Matrix.diagonal_apply]

/-- `sphereUnconstrainedDensityMatrix B n` is a density matrix for every `n : ℕ`. -/
theorem sphereUnconstrainedDensityMatrix_isDensityMatrix (B : BoundaryFusionRing J) (n : ℕ) :
    (sphereUnconstrainedDensityMatrix B n).IsDensityMatrix := by
  rw [sphereUnconstrainedDensityMatrix_def, isDensityMatrix_diagonal_ofReal]
  exact ⟨fun x ↦ (sphereUnconstrainedProb_pos B x).le, sum_sphereUnconstrainedProb_eq_one B n⟩

/-- Without the global boundary fusion constraint, the von Neumann entropy is purely the
area-law contribution proportional to `n`, with zero topological entanglement entropy. -/
theorem sphereUnconstrainedDensityMatrix_vonNeumannEntropy (B : BoundaryFusionRing J) (n : ℕ) :
    (sphereUnconstrainedDensityMatrix B n).vonNeumannEntropy =
      -(n : ℝ) * ∑ x : J,
        (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x ^ 2 / B.totalWeight) := by
  rw [sphereUnconstrainedDensityMatrix_def, vonNeumannEntropy_diagonal_ofReal]
  cases n with
  | zero =>
    simp [sphereUnconstrainedProb_def]
  | succ m =>
    let q : J → ℝ := fun z ↦ B.qdim z ^ 2 / B.totalWeight
    have hq_pos : ∀ z : J, 0 < q z := fun z ↦
      div_pos (sq_pos_of_pos (B.qdim_pos z)) B.totalWeight_pos
    have hq_ne : ∀ z : J, q z ≠ 0 := fun z ↦ (hq_pos z).ne'
    have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
    have hlog :
        ∀ x : Fin (m + 1) → J,
          Real.negMulLog (sphereUnconstrainedProb B x) =
            -(∑ i : Fin (m + 1), sphereUnconstrainedProb B x * Real.log (q (x i))) := by
      intro x
      have hlogp :
          Real.log (sphereUnconstrainedProb B x) = ∑ i : Fin (m + 1), Real.log (q (x i)) := by
        rw [sphereUnconstrainedProb_def, Real.log_prod (fun i _ ↦ hq_ne (x i))]
      rw [hneg, hlogp, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hlog, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hsite :
        ∀ i : Fin (m + 1),
          ∑ x : Fin (m + 1) → J, sphereUnconstrainedProb B x * Real.log (q (x i)) =
            ∑ z : J, q z * Real.log (q z) := by
      intro i
      let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ J) i
      rw [← Equiv.sum_comp e]
      have hprod :
          ∑ p : J × (Fin m → J),
              sphereUnconstrainedProb B (e p) * Real.log (q (e p i)) =
            ∑ z : J, ∑ y : Fin m → J,
              (q z * Real.log (q z)) * sphereUnconstrainedProb B y := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hi : e (z, y) i = z :=
          Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ J) i z y
        have hprob : sphereUnconstrainedProb B (e (z, y)) = q z * sphereUnconstrainedProb B y := by
          simp only [sphereUnconstrainedProb_def, q, e]
          rw [Fin.prod_univ_succAbove _ i]
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hi, hprob]
        ring
      rw [hprod]
      simp_rw [← Finset.mul_sum, sum_sphereUnconstrainedProb_eq_one B m, mul_one]
    simp_rw [hsite]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring

/-- For pointed/Abelian boundary fusion rings where every boundary anyon has quantum dimension `1`,
the unconstrained area-law density equals `-(n : ℝ) * ∑ x, (d_x^2 / D) * Real.log (d_x / D)`. -/
theorem sphereUnconstrainedDensityMatrix_vonNeumannEntropy_of_qdim_eq_one
    (B : BoundaryFusionRing J) (hq : ∀ x : J, B.qdim x = 1) (n : ℕ) :
    (sphereUnconstrainedDensityMatrix B n).vonNeumannEntropy =
      -(n : ℝ) * ∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight) := by
  rw [sphereUnconstrainedDensityMatrix_vonNeumannEntropy]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [hq x]

end Sphere

/-! ### Section 3.2: Ground States on a Torus (Cylinder Bipartition) -/

section Torus

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : ModularFusionRing I} {B : BoundaryFusionRing J}

/-- Orthogonal boundary-defect channel index type for a cylinder on a torus threaded by bulk
anyon `α`, with two closed entanglement boundaries of lengths `n₁` and `n₂` and gapped boundary
condition `G`. -/
abbrev TorusSectorChannel (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I) : Type _ :=
  (ab : J × J) ×
    (Fin (G.W α ab.1) × B.FusionChannel n₁ ab.1) ×
      (Fin (G.W (M.dual α) ab.2) × B.FusionChannel n₂ ab.2)

/-- Partition-function normalization `d_α^2 D^{n₁ + n₂ - 2}` of the cylinder reduced density
matrix in topological sector `α`. -/
def torusSectorNorm (M : ModularFusionRing I) (B : BoundaryFusionRing J) (n₁ n₂ : ℕ) (α : I) : ℝ :=
  M.qdim α ^ 2 * B.totalWeight ^ (n₁ + n₂ - 2)

lemma torusSectorNorm_def (M : ModularFusionRing I) (B : BoundaryFusionRing J) (n₁ n₂ : ℕ)
    (α : I) :
    torusSectorNorm M B n₁ n₂ α = M.qdim α ^ 2 * B.totalWeight ^ (n₁ + n₂ - 2) := by
  simp [torusSectorNorm]

theorem torusSectorNorm_pos (M : ModularFusionRing I) (B : BoundaryFusionRing J) (n₁ n₂ : ℕ)
    (α : I) :
    0 < torusSectorNorm M B n₁ n₂ α := by
  rw [torusSectorNorm_def]
  exact mul_pos (sq_pos_of_pos (M.qdim_pos α)) (pow_pos B.totalWeight_pos _)

theorem torusSectorNorm_ne_zero (M : ModularFusionRing I) (B : BoundaryFusionRing J) (n₁ n₂ : ℕ)
    (α : I) :
    torusSectorNorm M B n₁ n₂ α ≠ 0 :=
  (torusSectorNorm_pos M B n₁ n₂ α).ne'

/-- Cylinder partition-function sum rule `Ψ_α = d_α^2 D^{n₁ + n₂ - 2}` for `1 ≤ n₁` and `1 ≤ n₂`. -/
theorem sum_torusSector_weight (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α : I) :
    ∑ ch : TorusSectorChannel G n₁ n₂ α,
      B.configWeight ch.2.1.2.1 * B.configWeight ch.2.2.2.1 =
        torusSectorNorm M B n₁ n₂ α := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 :
      ∀ a : J,
        ∑ _ : Fin (G.W α a), ∑ ch₁ : B.FusionChannel n₁ a, B.configWeight ch₁.1 =
          (G.W α a : ℝ) * B.qdim a * B.totalWeight ^ (n₁ - 1) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [B.sum_multiFusion_mul_configWeight hn₁ a, mul_assoc]
  have h2 :
      ∀ b : J,
        ∑ _ : Fin (G.W (M.dual α) b), ∑ ch₂ : B.FusionChannel n₂ b, B.configWeight ch₂.1 =
          (G.W (M.dual α) b : ℝ) * B.qdim b * B.totalWeight ^ (n₂ - 1) := by
    intro b
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [B.sum_multiFusion_mul_configWeight hn₂ b, mul_assoc]
  have hfactor :
      ∀ a b : J,
        ∑ i : Fin (G.W α a), ∑ ch₁ : B.FusionChannel n₁ a,
          ∑ j : Fin (G.W (M.dual α) b), ∑ ch₂ : B.FusionChannel n₂ b,
            B.configWeight ch₁.1 * B.configWeight ch₂.1 =
          (∑ _ : Fin (G.W α a), ∑ ch₁ : B.FusionChannel n₁ a, B.configWeight ch₁.1) *
            (∑ _ : Fin (G.W (M.dual α) b), ∑ ch₂ : B.FusionChannel n₂ b, B.configWeight ch₂.1) := by
    intro a b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ch₁ _ ↦ ?_
    rw [← Finset.mul_sum]
    simp_rw [← Finset.mul_sum]
  simp_rw [hfactor, h1, h2]
  calc ∑ a : J, ∑ b : J,
          ((G.W α a : ℝ) * B.qdim a * B.totalWeight ^ (n₁ - 1)) *
            ((G.W (M.dual α) b : ℝ) * B.qdim b * B.totalWeight ^ (n₂ - 1))
      = ∑ a : J, ((G.W α a : ℝ) * B.qdim a * B.totalWeight ^ (n₁ - 1)) *
          ∑ b : J, ((G.W (M.dual α) b : ℝ) * B.qdim b * B.totalWeight ^ (n₂ - 1)) :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ a : J, (G.W α a : ℝ) * B.qdim a * B.totalWeight ^ (n₁ - 1)) *
          (∑ b : J, (G.W (M.dual α) b : ℝ) * B.qdim b * B.totalWeight ^ (n₂ - 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ((∑ a : J, (G.W α a : ℝ) * B.qdim a) * B.totalWeight ^ (n₁ - 1)) *
          ((∑ b : J, (G.W (M.dual α) b : ℝ) * B.qdim b) * B.totalWeight ^ (n₂ - 1)) := by
        simp_rw [← Finset.sum_mul]
    _ = (M.qdim α * B.totalWeight ^ (n₁ - 1)) * (M.qdim α * B.totalWeight ^ (n₂ - 1)) := by
        rw [← G.qdim_eq α, ← G.qdim_eq (M.dual α), M.qdim_dual α]
    _ = torusSectorNorm M B n₁ n₂ α := by
        have hexp : (n₁ - 1) + (n₂ - 1) = n₁ + n₂ - 2 := by omega
        rw [torusSectorNorm_def]
        calc (M.qdim α * B.totalWeight ^ (n₁ - 1)) * (M.qdim α * B.totalWeight ^ (n₂ - 1))
            = M.qdim α ^ 2 * (B.totalWeight ^ (n₁ - 1) * B.totalWeight ^ (n₂ - 1)) := by ring
          _ = M.qdim α ^ 2 * B.totalWeight ^ (n₁ + n₂ - 2) := by rw [← pow_add, hexp]

/-- Classical probability weight of a boundary-defect channel in cylinder sector `α`. -/
def torusSectorProb (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I)
    (ch : TorusSectorChannel G n₁ n₂ α) : ℝ :=
  (B.configWeight ch.2.1.2.1 * B.configWeight ch.2.2.2.1) / torusSectorNorm M B n₁ n₂ α

lemma torusSectorProb_def (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I)
    (ch : TorusSectorChannel G n₁ n₂ α) :
    torusSectorProb G n₁ n₂ α ch =
      (B.configWeight ch.2.1.2.1 * B.configWeight ch.2.2.2.1) /
        torusSectorNorm M B n₁ n₂ α := by
  simp [torusSectorProb]

theorem torusSectorProb_pos (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I)
    (ch : TorusSectorChannel G n₁ n₂ α) :
    0 < torusSectorProb G n₁ n₂ α ch := by
  rw [torusSectorProb_def]
  exact div_pos (mul_pos (B.configWeight_pos _) (B.configWeight_pos _))
    (torusSectorNorm_pos M B n₁ n₂ α)

theorem sum_torusSectorProb_eq_one (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α : I) :
    ∑ ch : TorusSectorChannel G n₁ n₂ α, torusSectorProb G n₁ n₂ α ch = 1 := by
  simp_rw [torusSectorProb_def]
  rw [← Finset.sum_div, sum_torusSector_weight G hn₁ hn₂ α,
    div_self (torusSectorNorm_ne_zero M B n₁ n₂ α)]

/-- Reduced density matrix `ρ_α` of a cylinder subsystem on a torus threaded by bulk anyon `α`
with two closed entanglement boundaries of lengths `n₁` and `n₂`. -/
def torusSectorDensityMatrix (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I) :
    Matrix (TorusSectorChannel G n₁ n₂ α) (TorusSectorChannel G n₁ n₂ α) ℂ :=
  Matrix.diagonal fun ch ↦ (torusSectorProb G n₁ n₂ α ch : ℂ)

lemma torusSectorDensityMatrix_def (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I) :
    torusSectorDensityMatrix G n₁ n₂ α =
      Matrix.diagonal fun ch ↦ (torusSectorProb G n₁ n₂ α ch : ℂ) := by
  simp [torusSectorDensityMatrix]

@[simp] theorem torusSectorDensityMatrix_apply (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (α : I)
    (ch₁ ch₂ : TorusSectorChannel G n₁ n₂ α) :
    torusSectorDensityMatrix G n₁ n₂ α ch₁ ch₂ =
      if ch₁ = ch₂ then (torusSectorProb G n₁ n₂ α ch₁ : ℂ) else 0 := by
  simp [torusSectorDensityMatrix_def, Matrix.diagonal_apply]

/-- For `1 ≤ n₁` and `1 ≤ n₂`, `torusSectorDensityMatrix G n₁ n₂ α` is a density matrix. -/
theorem torusSectorDensityMatrix_isDensityMatrix (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α : I) :
    (torusSectorDensityMatrix G n₁ n₂ α).IsDensityMatrix := by
  rw [torusSectorDensityMatrix_def, isDensityMatrix_diagonal_ofReal]
  exact ⟨fun ch ↦ (torusSectorProb_pos G n₁ n₂ α ch).le, sum_torusSectorProb_eq_one G hn₁ hn₂ α⟩

private lemma torusSectorProb_eq_mul_channelProb (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α : I) (ch : TorusSectorChannel G n₁ n₂ α) :
    torusSectorProb G n₁ n₂ α ch =
      (B.qdim ch.1.1 * B.qdim ch.1.2 / M.qdim α ^ 2) *
        B.channelProb n₁ ch.1.1 ch.2.1.2 * B.channelProb n₂ ch.1.2 ch.2.2.2 := by
  rw [torusSectorProb_def, torusSectorNorm_def, B.channelProb_def, B.channelProb_def]
  have hexp : (n₁ - 1) + (n₂ - 1) = n₁ + n₂ - 2 := by omega
  have h1 : B.qdim ch.1.1 ≠ 0 := B.qdim_ne_zero ch.1.1
  have h2 : B.qdim ch.1.2 ≠ 0 := B.qdim_ne_zero ch.1.2
  have hα : M.qdim α ^ 2 ≠ 0 := pow_ne_zero 2 (M.qdim_pos α).ne'
  have hD1 : B.totalWeight ^ (n₁ - 1) ≠ 0 := pow_ne_zero _ B.totalWeight_ne_zero
  have hD2 : B.totalWeight ^ (n₂ - 1) ≠ 0 := pow_ne_zero _ B.totalWeight_ne_zero
  rw [← hexp, pow_add]
  field_simp [h1, h2, hα, hD1, hD2]

private lemma negMulLog_mul_three {w p₁ p₂ : ℝ} (hw : 0 < w) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Real.negMulLog (w * p₁ * p₂) =
      Real.negMulLog w * p₁ * p₂ + w * Real.negMulLog p₁ * p₂ + w * p₁ * Real.negMulLog p₂ := by
  have hw1 : 0 < w * p₁ := mul_pos hw hp₁
  have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
  rw [hneg, hneg, hneg, hneg, Real.log_mul hw1.ne' hp₂.ne', Real.log_mul hw.ne' hp₁.ne']
  ring

private lemma torusSectorProb_mk (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α : I)
    (a b : J) (i : Fin (G.W α a)) (ch₁ : B.FusionChannel n₁ a)
    (j : Fin (G.W (M.dual α) b)) (ch₂ : B.FusionChannel n₂ b) :
    torusSectorProb G n₁ n₂ α ⟨(a, b), (i, ch₁), (j, ch₂)⟩ =
      (B.qdim a * B.qdim b / M.qdim α ^ 2) *
        B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂ :=
  torusSectorProb_eq_mul_channelProb G hn₁ hn₂ α ⟨(a, b), (i, ch₁), (j, ch₂)⟩

/-- Von Neumann entropy of the cylinder reduced density matrix in sector `α` for `2 ≤ n₁` and
`2 ≤ n₂`, yielding topological entanglement entropy `-2 * Real.log (B.totalWeight / M.qdim α)`. -/
theorem torusSectorDensityMatrix_vonNeumannEntropy (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (α : I) :
    (torusSectorDensityMatrix G n₁ n₂ α).vonNeumannEntropy =
      -((n₁ + n₂ : ℕ) : ℝ) *
          (∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)) -
        2 * Real.log (B.totalWeight / M.qdim α) := by
  have hn₁' : 1 ≤ n₁ := by omega
  have hn₂' : 1 ≤ n₂ := by omega
  rw [torusSectorDensityMatrix_def, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, torusSectorProb_mk G hn₁' hn₂' α]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set H : ℝ := ∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)
  have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
  have hinner_ab :
      ∀ a b : J,
        ∑ ch₁ : B.FusionChannel n₁ a, ∑ ch₂ : B.FusionChannel n₂ b,
          Real.negMulLog
            ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
              B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂) =
          (B.qdim a * B.qdim b / M.qdim α ^ 2) *
            (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) := by
    intro a b
    let w : ℝ := B.qdim a * B.qdim b / M.qdim α ^ 2
    have hw : 0 < w :=
      div_pos (mul_pos (B.qdim_pos a) (B.qdim_pos b)) (sq_pos_of_pos (M.qdim_pos α))
    have hterm :
        ∀ (ch₁ : B.FusionChannel n₁ a) (ch₂ : B.FusionChannel n₂ b),
          Real.negMulLog
            ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
              B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂) =
            Real.negMulLog w * B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂ +
              w * Real.negMulLog (B.channelProb n₁ a ch₁) * B.channelProb n₂ b ch₂ +
              w * B.channelProb n₁ a ch₁ * Real.negMulLog (B.channelProb n₂ b ch₂) :=
      fun ch₁ ch₂ ↦ negMulLog_mul_three hw (B.channelProb_pos n₁ a ch₁) (B.channelProb_pos n₂ b ch₂)
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 :
        ∑ ch₁ : B.FusionChannel n₁ a, ∑ ch₂ : B.FusionChannel n₂ b,
            Real.negMulLog w * B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂ =
          Real.negMulLog w := by
      simp_rw [← Finset.mul_sum, B.sum_channelProb_eq_one hn₂' b, mul_one, ← Finset.mul_sum,
        B.sum_channelProb_eq_one hn₁' a, mul_one]
    have hs2 :
        ∑ ch₁ : B.FusionChannel n₁ a, ∑ ch₂ : B.FusionChannel n₂ b,
            w * Real.negMulLog (B.channelProb n₁ a ch₁) * B.channelProb n₂ b ch₂ =
          w * (-(n₁ : ℝ) * H - Real.log (B.totalWeight / B.qdim a)) := by
      simp_rw [← Finset.mul_sum, B.sum_channelProb_eq_one hn₂' b, mul_one, ← Finset.mul_sum,
        B.sum_negMulLog_channelProb hn₁ a]
      rfl
    have hs3 :
        ∑ ch₁ : B.FusionChannel n₁ a, ∑ ch₂ : B.FusionChannel n₂ b,
            w * B.channelProb n₁ a ch₁ * Real.negMulLog (B.channelProb n₂ b ch₂) =
          w * (-(n₂ : ℝ) * H - Real.log (B.totalWeight / B.qdim b)) := by
      simp_rw [← Finset.mul_sum, B.sum_negMulLog_channelProb hn₂ b, ← Finset.sum_mul,
        ← Finset.mul_sum, B.sum_channelProb_eq_one hn₁' a, mul_one]
      rfl
    rw [hs1, hs2, hs3]
    have hlogw :
        Real.negMulLog w =
          w * (-Real.log (B.qdim a) - Real.log (B.qdim b) + 2 * Real.log (M.qdim α)) := by
      rw [hneg]
      dsimp [w]
      rw [Real.log_div (mul_ne_zero (B.qdim_ne_zero a) (B.qdim_ne_zero b))
          (pow_ne_zero 2 (M.qdim_pos α).ne'),
        Real.log_mul (B.qdim_ne_zero a) (B.qdim_ne_zero b), Real.log_pow]
      ring
    rw [hlogw, Real.log_div B.totalWeight_ne_zero (B.qdim_ne_zero a),
      Real.log_div B.totalWeight_ne_zero (B.qdim_ne_zero b),
      Real.log_div B.totalWeight_ne_zero (M.qdim_pos α).ne', Nat.cast_add]
    dsimp [H]
    ring
  have hswap :
      ∀ a b : J,
        (∑ ch₁ : B.FusionChannel n₁ a,
          (G.W (M.dual α) b : ℝ) * ∑ ch₂ : B.FusionChannel n₂ b,
            Real.negMulLog
              ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
                B.channelProb n₁ a ch₁ * B.channelProb n₂ b ch₂)) =
          (G.W (M.dual α) b : ℝ) *
            ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
              (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α))) := by
    intro a b
    rw [← Finset.mul_sum, hinner_ab a b]
  simp_rw [hswap]
  have hfactor :
      ∑ a : J, ∑ b : J,
          (G.W α a : ℝ) * ((G.W (M.dual α) b : ℝ) *
            ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
              (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)))) =
        ((∑ a : J, (G.W α a : ℝ) * B.qdim a) *
          (∑ b : J, (G.W (M.dual α) b : ℝ) * B.qdim b)) / M.qdim α ^ 2 *
          (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) := by
    calc ∑ a : J, ∑ b : J,
            (G.W α a : ℝ) * ((G.W (M.dual α) b : ℝ) *
              ((B.qdim a * B.qdim b / M.qdim α ^ 2) *
                (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α))))
        = ∑ a : J, ∑ b : J,
            (((G.W α a : ℝ) * B.qdim a) * ((G.W (M.dual α) b : ℝ) * B.qdim b)) *
              ((-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) /
                M.qdim α ^ 2) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a : J, ∑ b : J,
            ((G.W α a : ℝ) * B.qdim a) * ((G.W (M.dual α) b : ℝ) * B.qdim b)) *
            ((-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) /
              M.qdim α ^ 2) := by
          simp_rw [← Finset.sum_mul]
      _ = ((∑ a : J, (G.W α a : ℝ) * B.qdim a) *
            (∑ b : J, (G.W (M.dual α) b : ℝ) * B.qdim b)) / M.qdim α ^ 2 *
            (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
  rw [hfactor, ← G.qdim_eq α, ← G.qdim_eq (M.dual α), M.qdim_dual α]
  have hα : M.qdim α ≠ 0 := (M.qdim_pos α).ne'
  field_simp [hα]

/-- Direct-sum boundary-defect channel index type across all topological sectors `α : I` on a
torus cylinder. -/
abbrev TorusTotalChannel (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) : Type _ :=
  (α : I) × TorusSectorChannel G n₁ n₂ α

/-- Block-diagonal reduced density matrix `ρ = ⨁_α |ψ_α|^2 ρ_α` for a generic ground-state
superposition `∑_α ψ_α |ψ_α⟩` on a torus cylinder. -/
def torusSuperpositionDensityMatrix (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (ψ : I → ℂ) :
    Matrix (TorusTotalChannel G n₁ n₂) (TorusTotalChannel G n₁ n₂) ℂ :=
  Matrix.diagonal fun p ↦ ((‖ψ p.1‖ ^ 2 * torusSectorProb G n₁ n₂ p.1 p.2 : ℝ) : ℂ)

lemma torusSuperpositionDensityMatrix_def (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ) (ψ : I → ℂ) :
    torusSuperpositionDensityMatrix G n₁ n₂ ψ =
      Matrix.diagonal fun p ↦ ((‖ψ p.1‖ ^ 2 * torusSectorProb G n₁ n₂ p.1 p.2 : ℝ) : ℂ) := by
  simp [torusSuperpositionDensityMatrix]

@[simp] theorem torusSuperpositionDensityMatrix_apply (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ)
    (ψ : I → ℂ) (p q : TorusTotalChannel G n₁ n₂) :
    torusSuperpositionDensityMatrix G n₁ n₂ ψ p q =
      if p = q then ((‖ψ p.1‖ ^ 2 * torusSectorProb G n₁ n₂ p.1 p.2 : ℝ) : ℂ) else 0 := by
  simp [torusSuperpositionDensityMatrix_def, Matrix.diagonal_apply]

/-- Within a fixed topological sector `α`, `torusSuperpositionDensityMatrix` restricts to
`(‖ψ α‖ ^ 2 : ℂ) * torusSectorDensityMatrix G n₁ n₂ α`. -/
theorem torusSuperpositionDensityMatrix_apply_same (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ)
    (ψ : I → ℂ) (α : I) (ch₁ ch₂ : TorusSectorChannel G n₁ n₂ α) :
    torusSuperpositionDensityMatrix G n₁ n₂ ψ ⟨α, ch₁⟩ ⟨α, ch₂⟩ =
      (‖ψ α‖ ^ 2 : ℂ) * torusSectorDensityMatrix G n₁ n₂ α ch₁ ch₂ := by
  by_cases hch : ch₁ = ch₂
  · subst hch
    simp [Complex.ofReal_mul]
  · have hne : (⟨α, ch₁⟩ : TorusTotalChannel G n₁ n₂) ≠ ⟨α, ch₂⟩ := by
      intro h
      exact hch (eq_of_heq (Sigma.mk.inj h).2)
    simp [hne, hch]

/-- Off-diagonal sector blocks of `torusSuperpositionDensityMatrix` vanish identically. -/
theorem torusSuperpositionDensityMatrix_apply_ne (G : GappedBoundaryCond M B) (n₁ n₂ : ℕ)
    (ψ : I → ℂ) {α₁ α₂ : I} (hne : α₁ ≠ α₂)
    (ch₁ : TorusSectorChannel G n₁ n₂ α₁) (ch₂ : TorusSectorChannel G n₁ n₂ α₂) :
    torusSuperpositionDensityMatrix G n₁ n₂ ψ ⟨α₁, ch₁⟩ ⟨α₂, ch₂⟩ = 0 := by
  have hpq : (⟨α₁, ch₁⟩ : TorusTotalChannel G n₁ n₂) ≠ ⟨α₂, ch₂⟩ := fun h ↦
    hne (Sigma.mk.inj h).1
  simp [hpq]

/-- For `1 ≤ n₁`, `1 ≤ n₂`, and normalized amplitudes `∑ α, ‖ψ α‖ ^ 2 = 1`,
`torusSuperpositionDensityMatrix G n₁ n₂ ψ` is a density matrix. -/
theorem torusSuperpositionDensityMatrix_isDensityMatrix (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {ψ : I → ℂ} (hψ : ∑ α : I, ‖ψ α‖ ^ 2 = 1) :
    (torusSuperpositionDensityMatrix G n₁ n₂ ψ).IsDensityMatrix := by
  rw [torusSuperpositionDensityMatrix_def, isDensityMatrix_diagonal_ofReal]
  refine ⟨fun p ↦ mul_nonneg (sq_nonneg _) (torusSectorProb_pos G n₁ n₂ p.1 p.2).le, ?_⟩
  rw [Fintype.sum_sigma]
  simp_rw [← Finset.mul_sum, sum_torusSectorProb_eq_one G hn₁ hn₂, mul_one]
  exact hψ

private lemma negMulLog_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + Real.negMulLog a * b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
  rw [hneg, hneg, hneg, Real.log_mul ha'.ne' hb'.ne']
  ring

/-- Von Neumann entropy of the torus cylinder superposition state for `2 ≤ n₁` and `2 ≤ n₂`,
combining the area-law term, the averaged topological entropy `-2 ∑_α |ψ_α|^2 ln(D / d_α)`,
and the classical Shannon mixing entropy `-∑_α |ψ_α|^2 ln(|ψ_α|^2)`. -/
theorem torusSuperpositionDensityMatrix_vonNeumannEntropy (G : GappedBoundaryCond M B) {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) {ψ : I → ℂ} (hψ : ∑ α : I, ‖ψ α‖ ^ 2 = 1) :
    (torusSuperpositionDensityMatrix G n₁ n₂ ψ).vonNeumannEntropy =
      -((n₁ + n₂ : ℕ) : ℝ) *
          (∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)) -
        2 * ∑ α : I, ‖ψ α‖ ^ 2 * Real.log (B.totalWeight / M.qdim α) -
        ∑ α : I, ‖ψ α‖ ^ 2 * Real.log (‖ψ α‖ ^ 2) := by
  have hn₁' : 1 ≤ n₁ := by omega
  have hn₂' : 1 ≤ n₂ := by omega
  rw [torusSuperpositionDensityMatrix_def, vonNeumannEntropy_diagonal_ofReal, Fintype.sum_sigma]
  have hsec :
      ∀ α : I,
        ∑ ch : TorusSectorChannel G n₁ n₂ α,
          Real.negMulLog (‖ψ α‖ ^ 2 * torusSectorProb G n₁ n₂ α ch) =
          ‖ψ α‖ ^ 2 * (torusSectorDensityMatrix G n₁ n₂ α).vonNeumannEntropy +
            Real.negMulLog (‖ψ α‖ ^ 2) := by
    intro α
    simp_rw [fun ch ↦
      negMulLog_mul_of_nonneg (sq_nonneg ‖ψ α‖) (torusSectorProb_pos G n₁ n₂ α ch).le]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_torusSectorProb_eq_one G hn₁' hn₂' α, mul_one,
      torusSectorDensityMatrix_def, vonNeumannEntropy_diagonal_ofReal]
  simp_rw [hsec, torusSectorDensityMatrix_vonNeumannEntropy G hn₁ hn₂]
  set H : ℝ := ∑ x : J, (B.qdim x ^ 2 / B.totalWeight) * Real.log (B.qdim x / B.totalWeight)
  have hneg : ∀ t : ℝ, Real.negMulLog t = -t * Real.log t := fun _ ↦ rfl
  have hrew :
      ∀ α : I,
        ‖ψ α‖ ^ 2 * (-((n₁ + n₂ : ℕ) : ℝ) * H - 2 * Real.log (B.totalWeight / M.qdim α)) +
            Real.negMulLog (‖ψ α‖ ^ 2) =
          ‖ψ α‖ ^ 2 * (-((n₁ + n₂ : ℕ) : ℝ) * H) -
            2 * (‖ψ α‖ ^ 2 * Real.log (B.totalWeight / M.qdim α)) -
            ‖ψ α‖ ^ 2 * Real.log (‖ψ α‖ ^ 2) := by
    intro α
    rw [hneg]
    ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hψ, one_mul]

end Torus

end Papers.arxiv_2311_17569

end

end
