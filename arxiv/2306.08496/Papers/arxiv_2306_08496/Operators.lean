module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Mavlonov, Kh. N. Khushvaktov, G. P.
   Arzikulov, F. H. Haydarov, "On positive fixed points of operator of Hammerstein type with
   degenerate kernel and Gibbs Measures", arXiv:2306.08496 (v1),
   https://arxiv.org/abs/2306.08496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Nonlinear Renormalization and Hammerstein Operators on `[0, 1]`

This module formalizes the positive cones $C^+[0,1]$ and $C_0^+[0,1]$, the nonlinear
renormalization operator $R_k$, the Hammerstein integral operator $H_k$ of order $k$, and the
degenerate-kernel reduction of $H_3$ to a cubic polynomial operator $P$ on $\mathbb{R}^2$.

## Main declarations

- `UnitInterval`, `PositiveCone`, `NonzeroPositiveCone`: the compact interval $[0,1]$ and the
  cones $C^+[0,1]$ and $C_0^+[0,1]$ of nonnegative and nonzero nonnegative continuous functions.
- `renormOperator`, `hammersteinOperator`: the nonlinear operators $R_k$ and $H_k$ associated with
  a continuous kernel $K : C([0,1] \times [0,1], \mathbb{R})$ and order $k \in \mathbb{N}$.
- `exists_renormFixedPoint_iff_exists_posEigenvalue`: equivalence between nontrivial positive
  fixed points of $R_k$ and positive eigenvalues of $H_k$ for $k \ge 2$ (Lemma `l2.1.`).
- `renormFixedPointEquivHammersteinFixedPoint`, `ncard_renormFixedPoint_eq`: explicit bijection
  and equality of fixed-point cardinalities $N_{\mathrm{fix}}^+(R_k) = N_{\mathrm{fix}}^+(H_k)$
  for $k \ge 2$ (Lemma `l2.2.`).
- `degenerateKernel`, `degenerateCubicMap`, `hammerstein3FixedPointEquivCubicFixedPoint`,
  `ncard_hammerstein3FixedPoint_eq`: reduction of nontrivial positive fixed points of $H_3$ with
  degenerate kernel $K(t,u) = \varphi_1(t)\psi_1(u) + \varphi_2(t)\psi_2(u)$ to nontrivial
  nonnegative fixed points of the cubic operator $P$ on $\mathbb{R}^2$ (Lemma `l3.1.`).

## Source correspondence

- `arXiv:2306.08496v1`, `main.tex`, Sections 2.2 and 3 (lines
  285–418): cones $C^+[0,1]$ and $C_0^+[0,1]$, operators $R_k$ and $H_k$, Lemma `l2.1.`,
  Lemma `l2.2.`, degenerate-kernel operator $H_3$, cubic operator $P$, and Lemma `l3.1.`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08496

/-! ### Spin domain and positive cones -/

/-- The compact unit interval $[0, 1] \subset \mathbb{R}$ serving as the continuous spin space. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

/-- The positive cone $C^+[0,1] = \{f \in C([0,1], \mathbb{R}) : \forall t,\, 0 \le f(t)\}$. -/
def PositiveCone : Set C(UnitInterval, ℝ) := {f | ∀ t, 0 ≤ f t}

/-- The punctured positive cone $C_0^+[0,1] = C^+[0,1] \setminus \{0\}$. -/
def NonzeroPositiveCone : Set C(UnitInterval, ℝ) := {f | (∀ t, 0 ≤ f t) ∧ f ≠ 0}

@[simp]
theorem mem_positiveCone_iff {f : C(UnitInterval, ℝ)} :
    f ∈ PositiveCone ↔ ∀ t, 0 ≤ f t := Iff.rfl

@[simp]
theorem mem_nonzeroPositiveCone_iff {f : C(UnitInterval, ℝ)} :
    f ∈ NonzeroPositiveCone ↔ (∀ t, 0 ≤ f t) ∧ f ≠ 0 := Iff.rfl

/-- Every function in $C_0^+[0,1]$ lies in $C^+[0,1]$. -/
theorem NonzeroPositiveCone.subset_positiveCone :
    NonzeroPositiveCone ⊆ PositiveCone :=
  fun _ hf ↦ hf.1

/-- Any strictly positive continuous function on $[0,1]$ belongs to $C_0^+[0,1]$. -/
theorem mem_nonzeroPositiveCone_of_pos {f : C(UnitInterval, ℝ)} (hf : ∀ t, 0 < f t) :
    f ∈ NonzeroPositiveCone := by
  refine ⟨fun t ↦ (hf t).le, fun h0 ↦ ?_⟩
  have hpos := hf ⟨0, by norm_num⟩
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

/-- A nonzero nonnegative continuous function on $[0,1]$ is strictly positive at some point. -/
theorem exists_pos_of_mem_nonzeroPositiveCone {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) : ∃ t₀ : UnitInterval, 0 < f t₀ := by
  by_contra h
  push Not at h
  exact hf.2 (ContinuousMap.ext fun t ↦ le_antisymm (h t) (hf.1 t))

/-- Scaling by a strictly positive real preserves $C_0^+[0,1]$. -/
theorem smul_mem_nonzeroPositiveCone {c : ℝ} (hc : 0 < c) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) : c • f ∈ NonzeroPositiveCone := by
  refine ⟨fun t ↦ mul_nonneg hc.le (hf.1 t), fun h0 ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hf
  exact (mul_pos hc ht₀).ne' (DFunLike.congr_fun h0 t₀)

/-- A function on $\mathbb{R}$ nonnegative on $[0,1]$ has nonnegative integral over $[0,1]$. -/
theorem intervalIntegral_unit_nonneg_of_continuous {g : ℝ → ℝ}
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) :
    0 ≤ ∫ u in (0 : ℝ)..1, g u :=
  intervalIntegral.integral_nonneg zero_le_one hnonneg

/-- A continuous function on $\mathbb{R}$ nonnegative on $[0,1]$ and strictly positive at some
point of $[0,1]$ has strictly positive integral over $[0,1]$. -/
theorem intervalIntegral_unit_pos_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u)
    (hpos : ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, 0 < g u₀) :
    0 < ∫ u in (0 : ℝ)..1, g u :=
  intervalIntegral.integral_pos zero_lt_one hg.continuousOn
    (fun u hu ↦ hnonneg u ⟨hu.1.le, hu.2⟩) hpos

private lemma continuous_proj_comp (f : C(UnitInterval, ℝ)) :
    Continuous (fun u : ℝ ↦ f (Set.projIcc 0 1 zero_le_one u)) :=
  f.continuous.comp continuous_projIcc

private lemma integral_unit_pos_of_unit_witness {h : UnitInterval → ℝ}
    (hc : Continuous (fun u : ℝ ↦ h (Set.projIcc 0 1 zero_le_one u)))
    (hnonneg : ∀ t : UnitInterval, 0 ≤ h t) {t₀ : UnitInterval} (ht₀ : 0 < h t₀) :
    0 < ∫ u in (0 : ℝ)..1, h (Set.projIcc 0 1 zero_le_one u) := by
  refine intervalIntegral_unit_pos_of_continuous hc (fun u _ ↦ hnonneg _)
    ⟨(t₀ : ℝ), t₀.2, ?_⟩
  rw [Set.projIcc_val]
  exact ht₀

/-- For a strictly positive continuous kernel $K$ and $f \in C_0^+[0,1]$, the integral
$\int_0^1 K(t, u) f(u)\,du$ is strictly positive at every $t \in [0,1]$. -/
theorem intervalIntegral_kernel_mul_pos {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (t : UnitInterval) :
    0 < ∫ u in (0 : ℝ)..1,
      K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u) := by
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hf
  exact integral_unit_pos_of_unit_witness (h := fun s ↦ K (t, s) * f s)
    ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul (continuous_proj_comp f))
    (fun s ↦ mul_nonneg (hK t s).le (hf.1 s)) (mul_pos (hK t t₀) ht₀)

/-! ### Renormalization operator $R_k$ and Hammerstein operator $H_k$ -/

/-- The nonlinear renormalization operator $R_k$ on $C([0,1], \mathbb{R})$ defined by
$(R_k f)(t) = \left(\frac{\int_0^1 K(t, u) f(u)\,du}{\int_0^1 K(0, u) f(u)\,du}\right)^k$. -/
noncomputable def renormOperator (K : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ)
    (f : C(UnitInterval, ℝ)) : C(UnitInterval, ℝ) where
  toFun t :=
    ((∫ u in (0 : ℝ)..1,
        K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)) /
      (∫ u in (0 : ℝ)..1,
        K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
          f (Set.projIcc 0 1 zero_le_one u))) ^ k
  continuous_toFun := by
    have hcont : Continuous (fun p : UnitInterval × ℝ ↦
        K (p.1, Set.projIcc 0 1 zero_le_one p.2) * f (Set.projIcc 0 1 zero_le_one p.2)) :=
      (K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).mul
        (f.continuous.comp (continuous_projIcc.comp continuous_snd))
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont 0 1).div_const _).pow k

@[simp]
theorem renormOperator_apply (K : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ)
    (f : C(UnitInterval, ℝ)) (t : UnitInterval) :
    renormOperator K k f t =
      ((∫ u in (0 : ℝ)..1,
          K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)) /
        (∫ u in (0 : ℝ)..1,
          K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
            f (Set.projIcc 0 1 zero_le_one u))) ^ k :=
  rfl

/-- For a strictly positive kernel $K$ and $f \in C_0^+[0,1]$, $R_k f$ is strictly positive
everywhere on $[0,1]$. -/
theorem renormOperator_pos {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) (k : ℕ) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (t : UnitInterval) :
    0 < renormOperator K k f t :=
  pow_pos (div_pos (intervalIntegral_kernel_mul_pos hK hf t)
    (intervalIntegral_kernel_mul_pos hK hf ⟨0, by norm_num⟩)) k

/-- The renormalization operator $R_k$ maps $C_0^+[0,1]$ into $C_0^+[0,1]$. -/
theorem renormOperator_mem_nonzeroPositiveCone {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) (k : ℕ) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) :
    renormOperator K k f ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos (renormOperator_pos hK k hf)

/-- Every fixed point $f \in C_0^+[0,1]$ of $R_k$ is strictly positive everywhere on $[0,1]$. -/
theorem renormOperator_pos_of_fixedPoint {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (hfix : renormOperator K k f = f) (t : UnitInterval) :
    0 < f t := by
  rw [← hfix]
  exact renormOperator_pos hK k hf t

/-- Every fixed point $f \in C_0^+[0,1]$ of $R_k$ satisfies the normalization $f(0) = 1$. -/
theorem renormOperator_apply_zero_of_fixedPoint {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (hfix : renormOperator K k f = f) :
    f ⟨0, by norm_num⟩ = 1 := by
  have hden := (intervalIntegral_kernel_mul_pos hK hf ⟨0, by norm_num⟩).ne'
  rw [← hfix, renormOperator_apply, div_self hden, one_pow]

/-- Hammerstein's integral operator $H_k$ of order $k$ on $C([0,1], \mathbb{R})$ defined by
$(H_k f)(t) = \int_0^1 K(t, u) f(u)^k\,du$. -/
noncomputable def hammersteinOperator (K : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ)
    (f : C(UnitInterval, ℝ)) : C(UnitInterval, ℝ) where
  toFun t :=
    ∫ u in (0 : ℝ)..1,
      K (t, Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ k
  continuous_toFun := by
    have hcont : Continuous (fun p : UnitInterval × ℝ ↦
        K (p.1, Set.projIcc 0 1 zero_le_one p.2) *
          (f (Set.projIcc 0 1 zero_le_one p.2)) ^ k) :=
      (K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).mul
        ((f.continuous.comp (continuous_projIcc.comp continuous_snd)).pow k)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

@[simp]
theorem hammersteinOperator_apply (K : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ)
    (f : C(UnitInterval, ℝ)) (t : UnitInterval) :
    hammersteinOperator K k f t =
      ∫ u in (0 : ℝ)..1,
        K (t, Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ k :=
  rfl

/-- For a nonnegative kernel $K$, Hammerstein's operator $H_k$ preserves $C^+[0,1]$. -/
theorem hammersteinOperator_mem_positiveCone {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 ≤ K (t, u)) (k : ℕ) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ PositiveCone) :
    hammersteinOperator K k f ∈ PositiveCone := fun t ↦
  intervalIntegral_unit_nonneg_of_continuous
    (fun _ _ ↦ mul_nonneg (hK t _) (pow_nonneg (hf _) k))

private lemma pow_mem_nonzeroPositiveCone {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (k : ℕ) : f ^ k ∈ NonzeroPositiveCone := by
  refine ⟨fun t ↦ pow_nonneg (hf.1 t) k, fun h0 ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hf
  exact (pow_pos ht₀ k).ne' (DFunLike.congr_fun h0 t₀)

/-- For a strictly positive kernel $K$, Hammerstein's operator $H_k$ maps $C_0^+[0,1]$ into
$C_0^+[0,1]$. -/
theorem hammersteinOperator_mem_nonzeroPositiveCone {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) (k : ℕ) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) :
    hammersteinOperator K k f ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos fun t ↦
    intervalIntegral_kernel_mul_pos hK (pow_mem_nonzeroPositiveCone hf k) t

/-- Hammerstein's operator $H_k$ is homogeneous of degree $k$: $H_k(c f) = c^k H_k(f)$. -/
theorem hammersteinOperator_smul (K : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ)
    (c : ℝ) (f : C(UnitInterval, ℝ)) :
    hammersteinOperator K k (c • f) = (c ^ k) • hammersteinOperator K k f := by
  ext t
  simp only [hammersteinOperator_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_pow]
  have hrew : (fun u : ℝ ↦
      K (t, Set.projIcc 0 1 zero_le_one u) * (c ^ k * (f (Set.projIcc 0 1 zero_le_one u)) ^ k)) =
      (fun u : ℝ ↦ c ^ k *
        (K (t, Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ k)) := by
    funext u
    ring
  rw [hrew, intervalIntegral.integral_const_mul]

/-! ### Equivalence of fixed points and positive eigenvalues (Lemmas 2.1 and 2.2) -/

/-- Normalized linear integral transform
$g_f(t) = \frac{\int_0^1 K(t,u)f(u)\,du}{\int_0^1 K(0,u)f(u)\,du}$
associating an eigenfunction of $H_k$ to a fixed point of $R_k$. -/
noncomputable def renormToEigenFunc (K : C(UnitInterval × UnitInterval, ℝ))
    (f : C(UnitInterval, ℝ)) : C(UnitInterval, ℝ) where
  toFun t :=
    (∫ u in (0 : ℝ)..1,
        K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)) /
      (∫ u in (0 : ℝ)..1,
        K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
          f (Set.projIcc 0 1 zero_le_one u))
  continuous_toFun := by
    have hcont : Continuous (fun p : UnitInterval × ℝ ↦
        K (p.1, Set.projIcc 0 1 zero_le_one p.2) * f (Set.projIcc 0 1 zero_le_one p.2)) :=
      (K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).mul
        (f.continuous.comp (continuous_projIcc.comp continuous_snd))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont 0 1).div_const _

@[simp]
theorem renormToEigenFunc_apply (K : C(UnitInterval × UnitInterval, ℝ))
    (f : C(UnitInterval, ℝ)) (t : UnitInterval) :
    renormToEigenFunc K f t =
      (∫ u in (0 : ℝ)..1,
          K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)) /
        (∫ u in (0 : ℝ)..1,
          K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
            f (Set.projIcc 0 1 zero_le_one u)) :=
  rfl

/-- Normalized power transform $f_g(t) = (g(t) / g(0))^k$ associating a fixed point of $R_k$ to a
positive eigenfunction of $H_k$. -/
noncomputable def eigenToRenormFunc (k : ℕ) (g : C(UnitInterval, ℝ)) :
    C(UnitInterval, ℝ) :=
  ((g ⟨0, by norm_num⟩)⁻¹ • g) ^ k

@[simp]
theorem eigenToRenormFunc_apply (k : ℕ) (g : C(UnitInterval, ℝ)) (t : UnitInterval) :
    eigenToRenormFunc k g t = ((g ⟨0, by norm_num⟩)⁻¹ * g t) ^ k :=
  rfl

/-- If $R_k f = f$ and $f \in C_0^+[0,1]$, then $g_f \in C_0^+[0,1]$ is an eigenfunction of $H_k$
with eigenvalue $\lambda = \int_0^1 K(0, u) f(u)\,du > 0$. -/
theorem hammersteinOperator_renormToEigenFunc {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (hfix : renormOperator K k f = f) :
    hammersteinOperator K k (renormToEigenFunc K f) =
      (∫ u in (0 : ℝ)..1,
        K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
          f (Set.projIcc 0 1 zero_le_one u)) • renormToEigenFunc K f := by
  ext t
  simp only [hammersteinOperator_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hrew : (fun u : ℝ ↦
      K (t, Set.projIcc 0 1 zero_le_one u) *
        (renormToEigenFunc K f (Set.projIcc 0 1 zero_le_one u)) ^ k) =
      (fun u : ℝ ↦
      K (t, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)) := by
    funext u
    have hpow : (renormToEigenFunc K f (Set.projIcc 0 1 zero_le_one u)) ^ k =
        f (Set.projIcc 0 1 zero_le_one u) := DFunLike.congr_fun hfix _
    rw [hpow]
  rw [hrew, renormToEigenFunc_apply]
  exact (mul_div_cancel₀ _ (intervalIntegral_kernel_mul_pos hK hf ⟨0, by norm_num⟩).ne').symm

private lemma pos_of_hammerstein_posEigen {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : C(UnitInterval, ℝ)} (hg : g ∈ NonzeroPositiveCone)
    (heig : hammersteinOperator K k g = lam • g) (t : UnitInterval) :
    0 < g t := by
  have hHt : 0 < hammersteinOperator K k g t :=
    intervalIntegral_kernel_mul_pos hK (pow_mem_nonzeroPositiveCone hg k) t
  rw [heig, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hHt
  exact pos_of_mul_pos_right hHt hlam.le

/-- If $H_k g = \lambda g$ with $\lambda > 0$ and $g \in C_0^+[0,1]$, then $f_g \in C_0^+[0,1]$. -/
theorem eigenToRenormFunc_mem_nonzeroPositiveCone {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : C(UnitInterval, ℝ)} (hg : g ∈ NonzeroPositiveCone)
    (heig : hammersteinOperator K k g = lam • g) :
    eigenToRenormFunc k g ∈ NonzeroPositiveCone := by
  have hgpos := pos_of_hammerstein_posEigen hK hlam hg heig
  exact mem_nonzeroPositiveCone_of_pos fun t ↦
    pow_pos (mul_pos (inv_pos.mpr (hgpos ⟨0, by norm_num⟩)) (hgpos t)) k

/-- If $H_k g = \lambda g$ with $\lambda > 0$ and $g \in C_0^+[0,1]$, then $R_k f_g = f_g$. -/
theorem renormOperator_eigenToRenormFunc {K : C(UnitInterval × UnitInterval, ℝ)}
    (hK : ∀ t u, 0 < K (t, u)) {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : C(UnitInterval, ℝ)} (hg : g ∈ NonzeroPositiveCone)
    (heig : hammersteinOperator K k g = lam • g) :
    renormOperator K k (eigenToRenormFunc k g) = eigenToRenormFunc k g := by
  have hg0 : g ⟨0, by norm_num⟩ ≠ 0 :=
    (pos_of_hammerstein_posEigen hK hlam hg heig ⟨0, by norm_num⟩).ne'
  ext t
  rw [renormOperator_apply]
  have hint : ∀ s : UnitInterval,
      (∫ u in (0 : ℝ)..1,
        K (s, Set.projIcc 0 1 zero_le_one u) *
          eigenToRenormFunc k g (Set.projIcc 0 1 zero_le_one u)) =
      (g ⟨0, by norm_num⟩)⁻¹ ^ k * (lam * g s) := by
    intro s
    have hrew : (fun u : ℝ ↦
        K (s, Set.projIcc 0 1 zero_le_one u) *
          eigenToRenormFunc k g (Set.projIcc 0 1 zero_le_one u)) =
        (fun u : ℝ ↦
        (g ⟨0, by norm_num⟩)⁻¹ ^ k *
          (K (s, Set.projIcc 0 1 zero_le_one u) * (g (Set.projIcc 0 1 zero_le_one u)) ^ k)) := by
      funext u
      simp only [eigenToRenormFunc_apply, mul_pow]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, ← hammersteinOperator_apply,
      DFunLike.congr_fun heig s, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hint t, hint ⟨0, by norm_num⟩]
  have hc : (g ⟨0, by norm_num⟩)⁻¹ ^ k * lam ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (inv_ne_zero hg0)) hlam.ne'
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hc, eigenToRenormFunc_apply,
    div_eq_inv_mul, mul_comm]

/-- General equivalence for any $k \in \mathbb{N}$: $R_k f = f$ has a nontrivial positive
solution in $C_0^+[0,1]$ if and only if $H_k$ has a positive eigenvalue $\lambda > 0$ with
eigenfunction $g \in C_0^+[0,1]$. -/
theorem exists_renormFixedPoint_iff_exists_posEigenvalue_of_nat
    {K : C(UnitInterval × UnitInterval, ℝ)} (hK : ∀ t u, 0 < K (t, u)) (k : ℕ) :
    (∃ f ∈ NonzeroPositiveCone, renormOperator K k f = f) ↔
      (∃ lam : ℝ, 0 < lam ∧ ∃ g ∈ NonzeroPositiveCone, hammersteinOperator K k g = lam • g) := by
  constructor
  · rintro ⟨f, hf, hfix⟩
    let lam : ℝ := ∫ u in (0 : ℝ)..1,
      K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) * f (Set.projIcc 0 1 zero_le_one u)
    refine ⟨lam, intervalIntegral_kernel_mul_pos hK hf ⟨0, by norm_num⟩,
      renormToEigenFunc K f,
      mem_nonzeroPositiveCone_of_pos (fun t ↦ div_pos (intervalIntegral_kernel_mul_pos hK hf t)
        (intervalIntegral_kernel_mul_pos hK hf ⟨0, by norm_num⟩)),
      hammersteinOperator_renormToEigenFunc hK hf hfix⟩
  · rintro ⟨lam, hlam, g, hg, heig⟩
    exact ⟨eigenToRenormFunc k g,
      eigenToRenormFunc_mem_nonzeroPositiveCone hK hlam hg heig,
      renormOperator_eigenToRenormFunc hK hlam hg heig⟩

/-- Lemma `l2.1.`: for $k \ge 2$ and a strictly positive continuous kernel $K$, the
renormalization equation $R_k f = f$ has a nontrivial positive solution $f \in C_0^+[0,1]$ if and
only if Hammerstein's operator $H_k$ has a positive eigenvalue $\lambda > 0$ with eigenfunction
$g \in C_0^+[0,1]$. -/
theorem exists_renormFixedPoint_iff_exists_posEigenvalue
    {K : C(UnitInterval × UnitInterval, ℝ)} (hK : ∀ t u, 0 < K (t, u))
    {k : ℕ} (_hk : 2 ≤ k) :
    (∃ f ∈ NonzeroPositiveCone, renormOperator K k f = f) ↔
      (∃ lam : ℝ, 0 < lam ∧ ∃ g ∈ NonzeroPositiveCone, hammersteinOperator K k g = lam • g) :=
  exists_renormFixedPoint_iff_exists_posEigenvalue_of_nat hK k

/-- Rescaling an eigenfunction $g \in C_0^+[0,1]$ with $H_k g = \lambda_0 g$ ($\lambda_0 > 0$,
$k \ge 2$) by $(\lambda / \lambda_0)^{1/(k-1)}$ shows that every $\lambda > 0$ is an eigenvalue of
$H_k$. -/
theorem hammersteinOperator_posEigenvalue_of_posEigenvalue
    {K : C(UnitInterval × UnitInterval, ℝ)} {k : ℕ} (hk : 2 ≤ k)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam) {g : C(UnitInterval, ℝ)}
    (heig : hammersteinOperator K k g = lam₀ • g) :
    hammersteinOperator K k (((lam / lam₀) ^ ((1 : ℝ) / ((k : ℝ) - 1))) • g) =
      lam • (((lam / lam₀) ^ ((1 : ℝ) / ((k : ℝ) - 1))) • g) := by
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hratio : 0 < lam / lam₀ := div_pos hlam hlam₀
  rw [hammersteinOperator_smul, heig, smul_smul, smul_smul, ← Real.rpow_natCast,
    ← Real.rpow_mul hratio.le]
  have hexp : (1 : ℝ) / ((k : ℝ) - 1) * (k : ℝ) = (1 : ℝ) / ((k : ℝ) - 1) + 1 := by
    field_simp
    ring
  rw [hexp, Real.rpow_add hratio, Real.rpow_one]
  congr 1
  field_simp

/-- Rescaling an eigenfunction $g \in C_0^+[0,1]$ with $H_k g = \lambda g$ ($\lambda > 0$,
$k \ge 2$) by $\lambda^{-1/(k-1)}$ yields a nontrivial positive fixed point of $H_k$. -/
theorem hammersteinOperator_fixedPoint_of_posEigenvalue
    {K : C(UnitInterval × UnitInterval, ℝ)} {k : ℕ} (hk : 2 ≤ k)
    {lam : ℝ} (hlam : 0 < lam) {g : C(UnitInterval, ℝ)}
    (heig : hammersteinOperator K k g = lam • g) :
    hammersteinOperator K k ((lam ^ (-(1 : ℝ) / ((k : ℝ) - 1))) • g) =
      (lam ^ (-(1 : ℝ) / ((k : ℝ) - 1))) • g := by
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hammersteinOperator_smul, heig, smul_smul, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  have hexp : -(1 : ℝ) / ((k : ℝ) - 1) * (k : ℝ) = -(1 : ℝ) / ((k : ℝ) - 1) - 1 := by
    field_simp
    ring
  rw [hexp, Real.rpow_sub hlam, Real.rpow_one, div_mul_cancel₀ _ hlam.ne']

/-- Explicit bijection between nontrivial positive fixed points of $R_k$ and nontrivial positive
fixed points of $H_k$ for $k \ge 2$ and a strictly positive continuous kernel $K$. -/
noncomputable def renormFixedPointEquivHammersteinFixedPoint
    {K : C(UnitInterval × UnitInterval, ℝ)} (hK : ∀ t u, 0 < K (t, u))
    {k : ℕ} (hk : 2 ≤ k) :
    {f : C(UnitInterval, ℝ) // f ∈ NonzeroPositiveCone ∧ renormOperator K k f = f} ≃
      {g : C(UnitInterval, ℝ) // g ∈ NonzeroPositiveCone ∧ hammersteinOperator K k g = g} where
  toFun f :=
    let lam : ℝ := ∫ u in (0 : ℝ)..1,
      K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) * f.1 (Set.projIcc 0 1 zero_le_one u)
    have hlam : 0 < lam := intervalIntegral_kernel_mul_pos hK f.2.1 ⟨0, by norm_num⟩
    let c := lam ^ (-(1 : ℝ) / ((k : ℝ) - 1))
    ⟨c • renormToEigenFunc K f.1,
      smul_mem_nonzeroPositiveCone (Real.rpow_pos_of_pos hlam _)
        (mem_nonzeroPositiveCone_of_pos fun t ↦ div_pos
          (intervalIntegral_kernel_mul_pos hK f.2.1 t) hlam),
      hammersteinOperator_fixedPoint_of_posEigenvalue hk hlam
        (hammersteinOperator_renormToEigenFunc hK f.2.1 f.2.2)⟩
  invFun g :=
    ⟨eigenToRenormFunc k g.1,
      eigenToRenormFunc_mem_nonzeroPositiveCone hK zero_lt_one g.2.1 (by simpa using g.2.2),
      renormOperator_eigenToRenormFunc hK zero_lt_one g.2.1 (by simpa using g.2.2)⟩
  left_inv f := by
    apply Subtype.ext
    ext t
    dsimp only
    set lam : ℝ := ∫ u in (0 : ℝ)..1,
      K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) * f.1 (Set.projIcc 0 1 zero_le_one u)
    have hlam : 0 < lam := intervalIntegral_kernel_mul_pos hK f.2.1 ⟨0, by norm_num⟩
    set c := lam ^ (-(1 : ℝ) / ((k : ℝ) - 1))
    have hc : c ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    have hg0 : (c • renormToEigenFunc K f.1) ⟨0, by norm_num⟩ = c := by
      rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, renormToEigenFunc_apply,
        div_self hlam.ne', mul_one]
    rw [eigenToRenormFunc_apply, hg0, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
    exact DFunLike.congr_fun f.2.2 t
  right_inv g := by
    apply Subtype.ext
    have hk_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hg0 : 0 < g.1 ⟨0, by norm_num⟩ :=
      pos_of_hammerstein_posEigen hK zero_lt_one g.2.1 (by simpa using g.2.2) ⟨0, by norm_num⟩
    have hint : ∀ s : UnitInterval,
        (∫ u in (0 : ℝ)..1,
          K (s, Set.projIcc 0 1 zero_le_one u) *
            eigenToRenormFunc k g.1 (Set.projIcc 0 1 zero_le_one u)) =
        (g.1 ⟨0, by norm_num⟩)⁻¹ ^ k * g.1 s := by
      intro s
      have hrew : (fun u : ℝ ↦
          K (s, Set.projIcc 0 1 zero_le_one u) *
            eigenToRenormFunc k g.1 (Set.projIcc 0 1 zero_le_one u)) =
          (fun u : ℝ ↦
          (g.1 ⟨0, by norm_num⟩)⁻¹ ^ k *
            (K (s, Set.projIcc 0 1 zero_le_one u) *
              (g.1 (Set.projIcc 0 1 zero_le_one u)) ^ k)) := by
        funext u
        simp only [eigenToRenormFunc_apply, mul_pow]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, ← hammersteinOperator_apply, g.2.2]
    have hc_eq :
        ((∫ u in (0 : ℝ)..1,
          K (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
            eigenToRenormFunc k g.1 (Set.projIcc 0 1 zero_le_one u)) ^
          (-(1 : ℝ) / ((k : ℝ) - 1))) = g.1 ⟨0, by norm_num⟩ := by
      rw [hint ⟨0, by norm_num⟩, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hg0.le,
        ← Real.rpow_add_one hg0.ne', ← Real.rpow_mul hg0.le]
      have hexp : (-↑k + 1) * (-(1 : ℝ) / ((k : ℝ) - 1)) = 1 := by
        field_simp
        ring
      rw [hexp, Real.rpow_one]
    ext t
    dsimp only
    rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hc_eq, renormToEigenFunc_apply,
      hint t, hint ⟨0, by norm_num⟩]
    have hc0 : (g.1 ⟨0, by norm_num⟩)⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero hg0.ne')
    rw [mul_div_mul_left _ _ hc0, mul_div_cancel₀ _ hg0.ne']

/-- For $k \ge 2$, $R_k$ has a nontrivial positive fixed point if and only if $H_k$ has a
nontrivial positive fixed point. -/
theorem exists_renormFixedPoint_iff_exists_hammersteinFixedPoint
    {K : C(UnitInterval × UnitInterval, ℝ)} (hK : ∀ t u, 0 < K (t, u))
    {k : ℕ} (hk : 2 ≤ k) :
    (∃ f ∈ NonzeroPositiveCone, renormOperator K k f = f) ↔
      (∃ g ∈ NonzeroPositiveCone, hammersteinOperator K k g = g) :=
  let e := renormFixedPointEquivHammersteinFixedPoint hK hk
  ⟨fun ⟨f, hf⟩ ↦ ⟨(e ⟨f, hf⟩).1, (e ⟨f, hf⟩).2⟩,
    fun ⟨g, hg⟩ ↦ ⟨(e.symm ⟨g, hg⟩).1, (e.symm ⟨g, hg⟩).2⟩⟩

/-- For $k \ge 2$, the cardinalities of nontrivial positive fixed points of $R_k$ and $H_k$
coincide: $N_{\mathrm{fix}}^+(R_k) = N_{\mathrm{fix}}^+(H_k)$. -/
theorem ncard_renormFixedPoint_eq
    {K : C(UnitInterval × UnitInterval, ℝ)} (hK : ∀ t u, 0 < K (t, u))
    {k : ℕ} (hk : 2 ≤ k) :
    {f : C(UnitInterval, ℝ) | f ∈ NonzeroPositiveCone ∧ renormOperator K k f = f}.ncard =
      {g : C(UnitInterval, ℝ) | g ∈ NonzeroPositiveCone ∧ hammersteinOperator K k g = g}.ncard :=
  Set.ncard_congr' (renormFixedPointEquivHammersteinFixedPoint hK hk)

/-! ### Degenerate-kernel Hammerstein operator $H_3$ and cubic operator $P$ (Lemma 3.1) -/

/-- The rank-two degenerate kernel $K(t, u) = \varphi_1(t)\psi_1(u) + \varphi_2(t)\psi_2(u)$ on
$[0, 1] \times [0, 1]$. -/
def degenerateKernel (φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)) :
    C(UnitInterval × UnitInterval, ℝ) where
  toFun p := φ₁ p.1 * ψ₁ p.2 + φ₂ p.1 * ψ₂ p.2
  continuous_toFun :=
    ((φ₁.continuous.comp continuous_fst).mul (ψ₁.continuous.comp continuous_snd)).add
      ((φ₂.continuous.comp continuous_fst).mul (ψ₂.continuous.comp continuous_snd))

@[simp]
theorem degenerateKernel_apply (φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ))
    (t u : UnitInterval) :
    degenerateKernel φ₁ φ₂ ψ₁ ψ₂ (t, u) = φ₁ t * ψ₁ u + φ₂ t * ψ₂ u :=
  rfl

/-- Coefficient $\alpha_{11} = \int_0^1 \psi_1(u) \varphi_1^3(u)\,du$. -/
noncomputable def coeffAlpha11 (φ₁ ψ₁ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 3

/-- Coefficient $\alpha_{12} = \int_0^1 \psi_1(u) \varphi_1^2(u) \varphi_2(u)\,du$. -/
noncomputable def coeffAlpha12 (φ₁ φ₂ ψ₁ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₁ (Set.projIcc 0 1 zero_le_one u) *
      (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 2 * φ₂ (Set.projIcc 0 1 zero_le_one u)

/-- Coefficient $\alpha_{21} = \int_0^1 \psi_1(u) \varphi_1(u) \varphi_2^2(u)\,du$. -/
noncomputable def coeffAlpha21 (φ₁ φ₂ ψ₁ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₁ (Set.projIcc 0 1 zero_le_one u) *
      φ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 2

/-- Coefficient $\alpha_{22} = \int_0^1 \psi_1(u) \varphi_2^3(u)\,du$. -/
noncomputable def coeffAlpha22 (φ₂ ψ₁ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 3

/-- Coefficient $\beta_{11} = \int_0^1 \psi_2(u) \varphi_1^3(u)\,du$. -/
noncomputable def coeffBeta11 (φ₁ ψ₂ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₂ (Set.projIcc 0 1 zero_le_one u) * (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 3

/-- Coefficient $\beta_{12} = \int_0^1 \psi_2(u) \varphi_1^2(u) \varphi_2(u)\,du$. -/
noncomputable def coeffBeta12 (φ₁ φ₂ ψ₂ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₂ (Set.projIcc 0 1 zero_le_one u) *
      (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 2 * φ₂ (Set.projIcc 0 1 zero_le_one u)

/-- Coefficient $\beta_{21} = \int_0^1 \psi_2(u) \varphi_1(u) \varphi_2^2(u)\,du$. -/
noncomputable def coeffBeta21 (φ₁ φ₂ ψ₂ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₂ (Set.projIcc 0 1 zero_le_one u) *
      φ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 2

/-- Coefficient $\beta_{22} = \int_0^1 \psi_2(u) \varphi_2^3(u)\,du$. -/
noncomputable def coeffBeta22 (φ₂ ψ₂ : C(UnitInterval, ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ψ₂ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 3

private lemma integral_psi_phi_cube_pos {ψ φ : C(UnitInterval, ℝ)}
    (hψ : ∀ t, 0 ≤ ψ t) (hφ : ∀ t, 0 ≤ φ t) {t₀ : UnitInterval} (ht₀ : 0 < ψ t₀ * (φ t₀) ^ 3) :
    0 < ∫ u in (0 : ℝ)..1,
      ψ (Set.projIcc 0 1 zero_le_one u) * (φ (Set.projIcc 0 1 zero_le_one u)) ^ 3 :=
  integral_unit_pos_of_unit_witness (h := fun s ↦ ψ s * (φ s) ^ 3)
    ((continuous_proj_comp ψ).mul ((continuous_proj_comp φ).pow 3))
    (fun s ↦ mul_nonneg (hψ s) (pow_nonneg (hφ s) 3)) ht₀

private lemma integral_psi_phi_monomial_pos {ψ φ₁ φ₂ : C(UnitInterval, ℝ)} {p q : ℕ}
    (hψ : ∀ t, 0 ≤ ψ t) (hφ₁ : ∀ t, 0 ≤ φ₁ t) (hφ₂ : ∀ t, 0 ≤ φ₂ t)
    {t₀ : UnitInterval} (ht₀ : 0 < ψ t₀ * (φ₁ t₀) ^ p * (φ₂ t₀) ^ q) :
    0 < ∫ u in (0 : ℝ)..1,
      ψ (Set.projIcc 0 1 zero_le_one u) *
        (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ p * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ q :=
  integral_unit_pos_of_unit_witness (h := fun s ↦ ψ s * (φ₁ s) ^ p * (φ₂ s) ^ q)
    (((continuous_proj_comp ψ).mul ((continuous_proj_comp φ₁).pow p)).mul
      ((continuous_proj_comp φ₂).pow q))
    (fun s ↦ mul_nonneg (mul_nonneg (hψ s) (pow_nonneg (hφ₁ s) p)) (pow_nonneg (hφ₂ s) q)) ht₀

/-- Positivity of $\alpha_{11}$ when $\varphi_1, \psi_1 > 0$. -/
theorem coeffAlpha11_pos {φ₁ ψ₁ : C(UnitInterval, ℝ)}
    (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    0 < coeffAlpha11 φ₁ ψ₁ :=
  integral_psi_phi_cube_pos (fun s ↦ (hψ₁_pos s).le) (fun s ↦ (hφ₁_pos s).le)
    (t₀ := ⟨0, by norm_num⟩) (mul_pos (hψ₁_pos _) (pow_pos (hφ₁_pos _) 3))

/-- Positivity of $\alpha_{12}$ when $\varphi_1, \psi_1 > 0$ and $\varphi_2 \in C_0^+[0,1]$. -/
theorem coeffAlpha12_pos {φ₁ φ₂ ψ₁ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    0 < coeffAlpha12 φ₁ φ₂ ψ₁ := by
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hφ₂
  simpa [coeffAlpha12] using integral_psi_phi_monomial_pos (p := 2) (q := 1)
    (fun s ↦ (hψ₁_pos s).le) (fun s ↦ (hφ₁_pos s).le) hφ₂.1
    (mul_pos (mul_pos (hψ₁_pos t₀) (pow_pos (hφ₁_pos t₀) 2)) (by simpa using ht₀))

/-- Positivity of $\alpha_{21}$ when $\varphi_1, \psi_1 > 0$ and $\varphi_2 \in C_0^+[0,1]$. -/
theorem coeffAlpha21_pos {φ₁ φ₂ ψ₁ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    0 < coeffAlpha21 φ₁ φ₂ ψ₁ := by
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hφ₂
  simpa [coeffAlpha21] using integral_psi_phi_monomial_pos (p := 1) (q := 2)
    (fun s ↦ (hψ₁_pos s).le) (fun s ↦ (hφ₁_pos s).le) hφ₂.1
    (mul_pos (mul_pos (hψ₁_pos t₀) (by simpa using hφ₁_pos t₀)) (pow_pos ht₀ 2))

/-- Positivity of $\alpha_{22}$ when $\psi_1 > 0$ and $\varphi_2 \in C_0^+[0,1]$. -/
theorem coeffAlpha22_pos {φ₂ ψ₁ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    0 < coeffAlpha22 φ₂ ψ₁ := by
  obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hφ₂
  exact integral_psi_phi_cube_pos (fun s ↦ (hψ₁_pos s).le) hφ₂.1
    (mul_pos (hψ₁_pos t₀) (pow_pos ht₀ 3))

/-- Positivity of $\beta_{11}$ when $\varphi_1 > 0$ and $\psi_2 \in C_0^+[0,1]$. -/
theorem coeffBeta11_pos {φ₁ ψ₂ : C(UnitInterval, ℝ)}
    (hψ₂ : ψ₂ ∈ NonzeroPositiveCone) (hφ₁_pos : ∀ t, 0 < φ₁ t) :
    0 < coeffBeta11 φ₁ ψ₂ := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hψ₂
  exact integral_psi_phi_cube_pos hψ₂.1 (fun s ↦ (hφ₁_pos s).le)
    (mul_pos hs₀ (pow_pos (hφ₁_pos s₀) 3))

/-- Positivity of $\beta_{12}$ when $\varphi_1, \varphi_2 > 0$ and $\psi_2 \in C_0^+[0,1]$. -/
theorem coeffBeta12_pos {φ₁ φ₂ ψ₂ : C(UnitInterval, ℝ)}
    (hψ₂ : ψ₂ ∈ NonzeroPositiveCone) (hφ₁_pos : ∀ t, 0 < φ₁ t) (hφ₂_pos : ∀ t, 0 < φ₂ t) :
    0 < coeffBeta12 φ₁ φ₂ ψ₂ := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hψ₂
  simpa [coeffBeta12] using integral_psi_phi_monomial_pos (p := 2) (q := 1)
    hψ₂.1 (fun s ↦ (hφ₁_pos s).le) (fun s ↦ (hφ₂_pos s).le)
    (mul_pos (mul_pos hs₀ (pow_pos (hφ₁_pos s₀) 2)) (by simpa using hφ₂_pos s₀))

/-- Positivity of $\beta_{21}$ when $\varphi_1, \varphi_2 > 0$ and $\psi_2 \in C_0^+[0,1]$. -/
theorem coeffBeta21_pos {φ₁ φ₂ ψ₂ : C(UnitInterval, ℝ)}
    (hψ₂ : ψ₂ ∈ NonzeroPositiveCone) (hφ₁_pos : ∀ t, 0 < φ₁ t) (hφ₂_pos : ∀ t, 0 < φ₂ t) :
    0 < coeffBeta21 φ₁ φ₂ ψ₂ := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hψ₂
  simpa [coeffBeta21] using integral_psi_phi_monomial_pos (p := 1) (q := 2)
    hψ₂.1 (fun s ↦ (hφ₁_pos s).le) (fun s ↦ (hφ₂_pos s).le)
    (mul_pos (mul_pos hs₀ (by simpa using hφ₁_pos s₀)) (pow_pos (hφ₂_pos s₀) 2))

/-- Positivity of $\beta_{22}$ when $\varphi_2 > 0$ and $\psi_2 \in C_0^+[0,1]$. -/
theorem coeffBeta22_pos {φ₂ ψ₂ : C(UnitInterval, ℝ)}
    (hψ₂ : ψ₂ ∈ NonzeroPositiveCone) (hφ₂_pos : ∀ t, 0 < φ₂ t) :
    0 < coeffBeta22 φ₂ ψ₂ := by
  obtain ⟨s₀, hs₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hψ₂
  exact integral_psi_phi_cube_pos hψ₂.1 (fun s ↦ (hφ₂_pos s).le)
    (mul_pos hs₀ (pow_pos (hφ₂_pos s₀) 3))

/-- The cubic operator $P : \mathbb{R}^2 \to \mathbb{R}^2$ associated with the degenerate kernel
$K(t, u) = \varphi_1(t)\psi_1(u) + \varphi_2(t)\psi_2(u)$. -/
noncomputable def degenerateCubicMap (φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ))
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (coeffAlpha11 φ₁ ψ₁ * p.1 ^ 3 + 3 * coeffAlpha12 φ₁ φ₂ ψ₁ * p.1 ^ 2 * p.2 +
      3 * coeffAlpha21 φ₁ φ₂ ψ₁ * p.1 * p.2 ^ 2 + coeffAlpha22 φ₂ ψ₁ * p.2 ^ 3,
    coeffBeta11 φ₁ ψ₂ * p.1 ^ 3 + 3 * coeffBeta12 φ₁ φ₂ ψ₂ * p.1 ^ 2 * p.2 +
      3 * coeffBeta21 φ₁ φ₂ ψ₂ * p.1 * p.2 ^ 2 + coeffBeta22 φ₂ ψ₂ * p.2 ^ 3)

@[simp]
theorem degenerateCubicMap_apply (φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)) (x y : ℝ) :
    degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ (x, y) =
      (coeffAlpha11 φ₁ ψ₁ * x ^ 3 + 3 * coeffAlpha12 φ₁ φ₂ ψ₁ * x ^ 2 * y +
          3 * coeffAlpha21 φ₁ φ₂ ψ₁ * x * y ^ 2 + coeffAlpha22 φ₂ ψ₁ * y ^ 3,
        coeffBeta11 φ₁ ψ₂ * x ^ 3 + 3 * coeffBeta12 φ₁ φ₂ ψ₂ * x ^ 2 * y +
          3 * coeffBeta21 φ₁ φ₂ ψ₂ * x * y ^ 2 + coeffBeta22 φ₂ ψ₂ * y ^ 3) :=
  rfl

/-- For any $f \in C([0,1], \mathbb{R})$, $H_3(f)$ lies in the linear span of $\varphi_1$ and
$\varphi_2$ with coefficients $\int_0^1 \psi_1(u) f(u)^3\,du$ and
$\int_0^1 \psi_2(u) f(u)^3\,du$. -/
theorem hammerstein3_eq_linear_comb (φ₁ φ₂ ψ₁ ψ₂ f : C(UnitInterval, ℝ)) :
    hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 f =
      (∫ u in (0 : ℝ)..1,
        ψ₁ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) • φ₁ +
      (∫ u in (0 : ℝ)..1,
        ψ₂ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) • φ₂ := by
  ext t
  simp only [hammersteinOperator_apply, degenerateKernel_apply, ContinuousMap.add_apply,
    ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hrew : (fun u : ℝ ↦
      (φ₁ t * ψ₁ (Set.projIcc 0 1 zero_le_one u) + φ₂ t * ψ₂ (Set.projIcc 0 1 zero_le_one u)) *
        (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) =
      (fun u : ℝ ↦
        φ₁ t * (ψ₁ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) +
        φ₂ t * (ψ₂ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3)) := by
    funext u
    ring
  have hi₁ : IntervalIntegrable (fun u : ℝ ↦
      φ₁ t * (ψ₁ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_proj_comp ψ₁).mul
      ((continuous_proj_comp f).pow 3))).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun u : ℝ ↦
      φ₂ t * (ψ₂ (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_proj_comp ψ₂).mul
      ((continuous_proj_comp f).pow 3))).intervalIntegrable 0 1
  rw [hrew, intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma integral_psi_cube_smul_add (φ₁ φ₂ ψ : C(UnitInterval, ℝ)) (x y : ℝ) :
    (∫ u in (0 : ℝ)..1,
      ψ (Set.projIcc 0 1 zero_le_one u) *
        ((x • φ₁ + y • φ₂) (Set.projIcc 0 1 zero_le_one u)) ^ 3) =
      (∫ u in (0 : ℝ)..1,
        ψ (Set.projIcc 0 1 zero_le_one u) * (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 3) * x ^ 3 +
      3 * (∫ u in (0 : ℝ)..1,
        ψ (Set.projIcc 0 1 zero_le_one u) *
          (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 2 * φ₂ (Set.projIcc 0 1 zero_le_one u)) *
        x ^ 2 * y +
      3 * (∫ u in (0 : ℝ)..1,
        ψ (Set.projIcc 0 1 zero_le_one u) *
          φ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 2) *
        x * y ^ 2 +
      (∫ u in (0 : ℝ)..1,
        ψ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 3) * y ^ 3 := by
  let g₁ : ℝ → ℝ := fun u ↦
    x ^ 3 * (ψ (Set.projIcc 0 1 zero_le_one u) * (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 3)
  let g₂ : ℝ → ℝ := fun u ↦
    (3 * x ^ 2 * y) * (ψ (Set.projIcc 0 1 zero_le_one u) *
      (φ₁ (Set.projIcc 0 1 zero_le_one u)) ^ 2 * φ₂ (Set.projIcc 0 1 zero_le_one u))
  let g₃ : ℝ → ℝ := fun u ↦
    (3 * x * y ^ 2) * (ψ (Set.projIcc 0 1 zero_le_one u) *
      φ₁ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 2)
  let g₄ : ℝ → ℝ := fun u ↦
    y ^ 3 * (ψ (Set.projIcc 0 1 zero_le_one u) * (φ₂ (Set.projIcc 0 1 zero_le_one u)) ^ 3)
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_proj_comp ψ).mul
      ((continuous_proj_comp φ₁).pow 3))).intervalIntegrable 0 1
  have hg₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 1 :=
    (continuous_const.mul (((continuous_proj_comp ψ).mul
      ((continuous_proj_comp φ₁).pow 2)).mul (continuous_proj_comp φ₂))).intervalIntegrable 0 1
  have hg₃ : IntervalIntegrable g₃ MeasureTheory.volume 0 1 :=
    (continuous_const.mul (((continuous_proj_comp ψ).mul (continuous_proj_comp φ₁)).mul
      ((continuous_proj_comp φ₂).pow 2))).intervalIntegrable 0 1
  have hg₄ : IntervalIntegrable g₄ MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_proj_comp ψ).mul
      ((continuous_proj_comp φ₂).pow 3))).intervalIntegrable 0 1
  have hrew : (fun u : ℝ ↦
      ψ (Set.projIcc 0 1 zero_le_one u) *
        ((x • φ₁ + y • φ₂) (Set.projIcc 0 1 zero_le_one u)) ^ 3) =
      (fun u : ℝ ↦ g₁ u + g₂ u + g₃ u + g₄ u) := by
    funext u
    simp only [g₁, g₂, g₃, g₄, ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hrew, intervalIntegral.integral_add ((hg₁.add hg₂).add hg₃) hg₄,
    intervalIntegral.integral_add (hg₁.add hg₂) hg₃,
    intervalIntegral.integral_add hg₁ hg₂]
  simp only [g₁, g₂, g₃, g₄, intervalIntegral.integral_const_mul]
  ring

/-- Evaluation of $H_3$ on linear combinations $x \varphi_1 + y \varphi_2$ reduces directly to
the cubic operator $P(x, y)$. -/
theorem hammerstein3_smul_add_smul (φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)) (x y : ℝ) :
    hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 (x • φ₁ + y • φ₂) =
      (degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ (x, y)).1 • φ₁ +
        (degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ (x, y)).2 • φ₂ := by
  rw [hammerstein3_eq_linear_comb]
  congr 2
  · exact integral_psi_cube_smul_add φ₁ φ₂ ψ₁ x y
  · exact integral_psi_cube_smul_add φ₁ φ₂ ψ₂ x y

/-- Explicit bijection between nontrivial positive fixed points of the degenerate-kernel
Hammerstein operator $H_3$ and nontrivial nonnegative fixed points of the cubic operator $P$
on $\mathbb{R}^2$ (Lemma 3.1). -/
noncomputable def hammerstein3FixedPointEquivCubicFixedPoint
    {φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hψ₂ : ψ₂ ∈ NonzeroPositiveCone)
    (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    {f : C(UnitInterval, ℝ) //
      f ∈ NonzeroPositiveCone ∧ hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 f = f} ≃
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0 ∧ degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ p = p} where
  toFun f :=
    let c₁ := ∫ u in (0 : ℝ)..1,
      ψ₁ (Set.projIcc 0 1 zero_le_one u) * (f.1 (Set.projIcc 0 1 zero_le_one u)) ^ 3
    let c₂ := ∫ u in (0 : ℝ)..1,
      ψ₂ (Set.projIcc 0 1 zero_le_one u) * (f.1 (Set.projIcc 0 1 zero_le_one u)) ^ 3
    have hf_decomp : f.1 = c₁ • φ₁ + c₂ • φ₂ := by
      rw [← f.2.2, hammerstein3_eq_linear_comb]
    have hc₁_pos : 0 < c₁ := by
      obtain ⟨t₀, ht₀⟩ := exists_pos_of_mem_nonzeroPositiveCone f.2.1
      exact integral_unit_pos_of_unit_witness (h := fun s ↦ ψ₁ s * (f.1 s) ^ 3)
        ((continuous_proj_comp ψ₁).mul ((continuous_proj_comp f.1).pow 3))
        (fun s ↦ mul_nonneg (hψ₁_pos s).le (pow_nonneg (f.2.1.1 s) 3))
        (mul_pos (hψ₁_pos t₀) (pow_pos ht₀ 3))
    have hc₂_nonneg : 0 ≤ c₂ :=
      intervalIntegral_unit_nonneg_of_continuous
        (fun _ _ ↦ mul_nonneg (hψ₂.1 _) (pow_nonneg (f.2.1.1 _) 3))
    have hf_pos : ∀ t, 0 < f.1 t := by
      intro t
      rw [DFunLike.congr_fun hf_decomp t]
      exact add_pos_of_pos_of_nonneg (mul_pos hc₁_pos (hφ₁_pos t))
        (mul_nonneg hc₂_nonneg (hφ₂.1 t))
    have hc₂_pos : 0 < c₂ := by
      obtain ⟨s₀, hs₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hψ₂
      exact integral_unit_pos_of_unit_witness (h := fun s ↦ ψ₂ s * (f.1 s) ^ 3)
        ((continuous_proj_comp ψ₂).mul ((continuous_proj_comp f.1).pow 3))
        (fun s ↦ mul_nonneg (hψ₂.1 s) (pow_nonneg (f.2.1.1 s) 3))
        (mul_pos hs₀ (pow_pos (hf_pos s₀) 3))
    have hP1 : (degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ (c₁, c₂)).1 = c₁ := by
      have h1 := integral_psi_cube_smul_add φ₁ φ₂ ψ₁ c₁ c₂
      rw [← hf_decomp] at h1
      exact h1.symm
    have hP2 : (degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ (c₁, c₂)).2 = c₂ := by
      have h2 := integral_psi_cube_smul_add φ₁ φ₂ ψ₂ c₁ c₂
      rw [← hf_decomp] at h2
      exact h2.symm
    ⟨(c₁, c₂), hc₁_pos.le, hc₂_pos.le,
      fun h0 ↦ hc₁_pos.ne' (congrArg Prod.fst h0), Prod.ext hP1 hP2⟩
  invFun p :=
    let f₀ := p.1.1 • φ₁ + p.1.2 • φ₂
    have hf₀_mem : f₀ ∈ NonzeroPositiveCone := by
      refine ⟨fun t ↦ add_nonneg (mul_nonneg p.2.1 (hφ₁_pos t).le)
          (mul_nonneg p.2.2.1 (hφ₂.1 t)), fun h0 ↦ ?_⟩
      by_cases hx : p.1.1 = 0
      · have hy_pos : 0 < p.1.2 :=
          lt_of_le_of_ne p.2.2.1 fun hy ↦ p.2.2.2.1 (Prod.ext hx hy.symm)
        obtain ⟨t₂, ht₂⟩ := exists_pos_of_mem_nonzeroPositiveCone hφ₂
        have hpos : 0 < p.1.1 * φ₁ t₂ + p.1.2 * φ₂ t₂ :=
          add_pos_of_nonneg_of_pos (mul_nonneg p.2.1 (hφ₁_pos t₂).le) (mul_pos hy_pos ht₂)
        exact hpos.ne' (DFunLike.congr_fun h0 t₂)
      · have hx_pos : 0 < p.1.1 := lt_of_le_of_ne p.2.1 (Ne.symm hx)
        have hpos : 0 < p.1.1 * φ₁ ⟨0, by norm_num⟩ + p.1.2 * φ₂ ⟨0, by norm_num⟩ :=
          add_pos_of_pos_of_nonneg (mul_pos hx_pos (hφ₁_pos ⟨0, by norm_num⟩))
            (mul_nonneg p.2.2.1 (hφ₂.1 ⟨0, by norm_num⟩))
        exact hpos.ne' (DFunLike.congr_fun h0 ⟨0, by norm_num⟩)
    have hf₀_fix : hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 f₀ = f₀ := by
      dsimp only [f₀]
      rw [hammerstein3_smul_add_smul, p.2.2.2.2]
    ⟨f₀, hf₀_mem, hf₀_fix⟩
  left_inv f := by
    apply Subtype.ext
    dsimp only
    rw [← hammerstein3_eq_linear_comb]
    exact f.2.2
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      exact (integral_psi_cube_smul_add φ₁ φ₂ ψ₁ p.1.1 p.1.2).trans (congrArg Prod.fst p.2.2.2.2)
    · dsimp only
      exact (integral_psi_cube_smul_add φ₁ φ₂ ψ₂ p.1.1 p.1.2).trans (congrArg Prod.snd p.2.2.2.2)

/-- Hammerstein's operator $H_3$ with degenerate kernel has a nontrivial positive fixed point
if and only if the cubic operator $P$ has a nontrivial nonnegative fixed point (Lemma 3.1). -/
theorem exists_hammerstein3FixedPoint_iff_exists_cubicFixedPoint
    {φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hψ₂ : ψ₂ ∈ NonzeroPositiveCone)
    (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    (∃ f ∈ NonzeroPositiveCone,
        hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 f = f) ↔
      (∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0 ∧
        degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ p = p) :=
  let e := hammerstein3FixedPointEquivCubicFixedPoint hφ₂ hψ₂ hφ₁_pos hψ₁_pos
  ⟨fun ⟨f, hf⟩ ↦ ⟨(e ⟨f, hf⟩).1, (e ⟨f, hf⟩).2⟩,
    fun ⟨p, hp⟩ ↦ ⟨(e.symm ⟨p, hp⟩).1, (e.symm ⟨p, hp⟩).2⟩⟩

/-- The cardinalities of nontrivial positive fixed points of $H_3$ and nontrivial nonnegative
fixed points of $P$ coincide: $N_{\mathrm{fix}}^+(H_3) = N_{\mathrm{fix}}^+(P)$ (Lemma 3.1). -/
theorem ncard_hammerstein3FixedPoint_eq
    {φ₁ φ₂ ψ₁ ψ₂ : C(UnitInterval, ℝ)}
    (hφ₂ : φ₂ ∈ NonzeroPositiveCone) (hψ₂ : ψ₂ ∈ NonzeroPositiveCone)
    (hφ₁_pos : ∀ t, 0 < φ₁ t) (hψ₁_pos : ∀ t, 0 < ψ₁ t) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧
          hammersteinOperator (degenerateKernel φ₁ φ₂ ψ₁ ψ₂) 3 f = f}.ncard =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ 0 ∧
        degenerateCubicMap φ₁ φ₂ ψ₁ ψ₂ p = p}.ncard :=
  Set.ncard_congr' (hammerstein3FixedPointEquivCubicFixedPoint hφ₂ hψ₂ hφ₁_pos hψ₁_pos)

end Papers.arxiv_2306_08496
