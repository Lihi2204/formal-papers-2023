module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Adrish Banerjee, Udaya
   Parampalli, "Two-Dimensional Z-Complementary Array Quads with Low Column Sequence PMEPRs",
   arXiv:2308.06690 (v1), https://arxiv.org/abs/2308.06690. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.CrossZComplementary
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Local Compatibility Layer for 1D Golay Complementary Sequence Carriers

Provides the 1D sequence carriers (`aperiodicCrossCorr`, `aperiodicAutoCorr`, `IsConstantUnitNorm`,
`phaseRoot`, `IsQarySequence`, `IsGolayComplementaryPair`, `ofdmEnvelope`, `pmepr`) and their
foundational lemmas on top of `PaperLib.InformationTheory.Coding.ComplementaryCode`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_06690

/-- 1D aperiodic cross-correlation function
$\rho_{\mathbf{x}, \mathbf{y}}(\tau) = \sum_{u, v : v - u = \tau} x_u \overline{y_v}$,
defined as the sign-reversed `PaperLib.InformationTheory.aperiodicCrossCorr`. -/
def aperiodicCrossCorr {N : ℕ} (x y : Fin N → ℂ) (τ : ℤ) : ℂ :=
  PaperLib.InformationTheory.aperiodicCrossCorr x y (-τ)

/-- Double-sum Kronecker representation of `aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr_eq_sum_ite {N : ℕ} (x y : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr x y τ =
      ∑ u : Fin N, ∑ v : Fin N,
        if (v.1 : ℤ) - (u.1 : ℤ) = τ then x u * star (y v) else 0 := by
  rw [aperiodicCrossCorr, PaperLib.InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : ((u.1 : ℤ) - (v.1 : ℤ) = -τ) ↔ ((v.1 : ℤ) - (u.1 : ℤ) = τ) := by omega
  simp only [hiff]

/-- Explicit `Fin (N - τ.natAbs)` sum formula for `aperiodicCrossCorr` at $0 \le \tau < N$. -/
theorem aperiodicCrossCorr_of_nonneg {N : ℕ} (x y : Fin N → ℂ) {τ : ℤ}
    (hτ0 : 0 ≤ τ) (hτlt : τ < (N : ℤ)) :
    aperiodicCrossCorr x y τ =
      ∑ j : Fin (N - τ.natAbs),
        x ⟨j.1, by omega⟩ * star (y ⟨j.1 + τ.natAbs, by omega⟩) := by
  rw [aperiodicCrossCorr_eq_sum_ite]
  have hinner : ∀ u : Fin N,
      (∑ v : Fin N, if (v.1 : ℤ) - (u.1 : ℤ) = τ then x u * star (y v) else 0) =
      if h : u.1 + τ.natAbs < N then x u * star (y ⟨u.1 + τ.natAbs, h⟩) else 0 := by
    intro u
    by_cases h : u.1 + τ.natAbs < N
    · rw [dite_eq_left h]
      have hterm : ∀ v : Fin N,
          (if (v.1 : ℤ) - (u.1 : ℤ) = τ then x u * star (y v) else 0) =
          if v = ⟨u.1 + τ.natAbs, h⟩ then x u * star (y ⟨u.1 + τ.natAbs, h⟩) else 0 := by
        intro v
        by_cases hv : v = ⟨u.1 + τ.natAbs, h⟩
        · subst hv
          rw [ite_eq_left (by simp only; omega), ite_eq_left rfl]
        · have hne : (v.1 : ℤ) - (u.1 : ℤ) ≠ τ := by
            intro heq; apply hv; ext; simp only; omega
          rw [ite_eq_right hne, ite_eq_right hv]
      rw [Finset.sum_congr rfl (fun v _ ↦ hterm v), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hv : v.1 < N := v.isLt
      exact ite_eq_right (by omega)
  rw [Finset.sum_congr rfl (fun u _ ↦ hinner u)]
  rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin N ↦ u.1 + τ.natAbs < N) Finset.univ)]
  · refine Finset.sum_nbij'
      (fun u : Fin N ↦ (⟨u.1 % (N - τ.natAbs), Nat.mod_lt _ (by omega)⟩ : Fin (N - τ.natAbs)))
      (fun j : Fin (N - τ.natAbs) ↦ (⟨j.1, by omega⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.isLt; omega⟩)
      (fun u hu ↦ Fin.ext (Nat.mod_eq_of_lt (by have := (Finset.mem_filter.mp hu).2; omega)))
      (fun j _ ↦ Fin.ext (Nat.mod_eq_of_lt j.isLt)) ?_
    intro u hu
    have hu' : u.1 + τ.natAbs < N := (Finset.mem_filter.mp hu).2
    have hmod : u.1 % (N - τ.natAbs) = u.1 := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left hu']
    congr 2 <;> [skip; congr 1] <;> apply Fin.ext <;> dsimp <;> omega
  · intro u _ hu
    exact dite_eq_right fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)

/-- Vanishing of `aperiodicCrossCorr` when $\lvert \tau \rvert \ge N$. -/
theorem aperiodicCrossCorr_eq_zero_of_abs_le {N : ℕ} (x y : Fin N → ℂ) {τ : ℤ}
    (hτ : (N : ℤ) ≤ |τ|) : aperiodicCrossCorr x y τ = 0 :=
  PaperLib.InformationTheory.aperiodicCrossCorr_eq_zero_of_le x y (by simpa [abs_neg] using hτ)

/-- 1D aperiodic auto-correlation function $\rho_{\mathbf{x}}(\tau) =
\rho_{\mathbf{x}, \mathbf{x}}(\tau)$. -/
def aperiodicAutoCorr {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr x x τ

/-- Reduction of `aperiodicAutoCorr` to `aperiodicCrossCorr`. -/
@[simp, grind =]
theorem aperiodicAutoCorr_apply {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr x τ = aperiodicCrossCorr x x τ := rfl

/-- Conjugate reflection symmetry
$\rho_{\mathbf{x}}(-\tau) = \overline{\rho_{\mathbf{x}}(\tau)}$. -/
theorem aperiodicAutoCorr_neg {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr x (-τ) = star (aperiodicAutoCorr x τ) := by
  rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply, aperiodicCrossCorr, aperiodicCrossCorr,
    neg_neg]
  simpa using PaperLib.InformationTheory.aperiodicCrossCorr_neg x x (-τ)

/-- A complex sequence $\mathbf{x} \in \mathbb{C}^N$ has constant unit norm if
$\lVert x_j \rVert = 1$ for every $j$. -/
def IsConstantUnitNorm {N : ℕ} (x : Fin N → ℂ) : Prop :=
  ∀ j : Fin N, ‖x j‖ = 1

/-- Definitional characterization of `IsConstantUnitNorm`. -/
theorem isConstantUnitNorm_iff {N : ℕ} (x : Fin N → ℂ) :
    IsConstantUnitNorm x ↔ ∀ j : Fin N, ‖x j‖ = 1 := Iff.rfl

/-- Zero-lag aperiodic auto-correlation of a unimodular length-$N$ sequence equals $N$. -/
theorem IsConstantUnitNorm.aperiodicAutoCorr_zero {N : ℕ} {x : Fin N → ℂ}
    (hx : IsConstantUnitNorm x) : aperiodicAutoCorr x 0 = (N : ℂ) := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr, neg_zero,
    ← PaperLib.InformationTheory.aperiodicAutoCorr_apply]
  exact PaperLib.InformationTheory.aperiodicAutoCorr_zero_of_norm_eq_one hx

/-- Canonical $q$-th phase root $\exp(2\pi i k / q)$ for $k \in \mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def phaseRoot (q : ℕ) (k : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ))

/-- Evaluation formula for `phaseRoot`. -/
theorem phaseRoot_apply (q : ℕ) (k : ZMod q) :
    phaseRoot q k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) := rfl

/-- Unimodularity $\lVert \mathrm{phaseRoot}\,q\,k \rVert = 1$. -/
@[simp]
theorem norm_phaseRoot (q : ℕ) (k : ZMod q) : ‖phaseRoot q k‖ = 1 := by
  rw [phaseRoot_apply]
  have h : 2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (k.val : ℝ) / (q : ℝ))

/-- Conjugation identity $\overline{\mathrm{phaseRoot}\,q\,k} = \mathrm{phaseRoot}\,q\,(-k)$. -/
theorem star_phaseRoot {q : ℕ} [NeZero q] (k : ZMod q) :
    star (phaseRoot q k) = phaseRoot q (-k) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [phaseRoot_apply, phaseRoot_apply]
  change starRingEnd ℂ (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) =
      -(2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hconj]
  by_cases hk : k = 0
  · subst hk; simp
  · have hklt : k.val < q := k.val_lt
    have hneg : (-k).val = q - k.val := by
      have hsum := ZMod.val_add (-k) k
      rw [neg_add_cancel, ZMod.val_zero] at hsum
      have h1 : (-k).val < q := (-k).val_lt
      have h2 : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
      have h3 : 0 < (-k).val := Nat.pos_of_ne_zero fun h0 ↦
        hk (neg_eq_zero.mp ((ZMod.val_eq_zero (-k)).mp h0))
      rcases Nat.dvd_of_mod_eq_zero hsum.symm with ⟨m, hm⟩
      have hm1 : m = 1 := by nlinarith
      rw [hm1, mul_one] at hm
      omega
    rw [hneg, Nat.cast_sub (le_of_lt hklt)]
    have harg : 2 * Real.pi * Complex.I * ((q : ℂ) - (k.val : ℂ)) / (q : ℂ) =
        -(2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) + 2 * Real.pi * Complex.I := by
      field_simp [hqC]; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A complex sequence $\mathbf{x} \in \mathbb{C}^N$ is $q$-ary if every entry is a $q$-th phase
root $\mathrm{phaseRoot}\,q\,k$. -/
def IsQarySequence (q N : ℕ) (x : Fin N → ℂ) : Prop :=
  ∀ j : Fin N, ∃ k : ZMod q, x j = phaseRoot q k

/-- Pointwise characterization of `IsQarySequence`. -/
theorem isQarySequence_iff (q N : ℕ) (x : Fin N → ℂ) :
    IsQarySequence q N x ↔ ∀ j : Fin N, ∃ k : ZMod q, x j = phaseRoot q k := Iff.rfl

/-- Every $q$-ary sequence has constant unit norm. -/
theorem IsQarySequence.isConstantUnitNorm {q N : ℕ} {x : Fin N → ℂ}
    (hx : IsQarySequence q N x) : IsConstantUnitNorm x := by
  intro j
  rcases hx j with ⟨k, hk⟩
  rw [hk, norm_phaseRoot]

/-- A pair $(\mathbf{x}, \mathbf{y})$ of length-$N$ complex sequences is a Golay complementary pair
(1D-GCP) if $\rho_{\mathbf{x}}(\tau) + \rho_{\mathbf{y}}(\tau) = 0$ for all $\tau \neq 0$. -/
def IsGolayComplementaryPair {N : ℕ} (x y : Fin N → ℂ) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr x τ + aperiodicAutoCorr y τ = 0

/-- Definitional characterization of `IsGolayComplementaryPair`. -/
theorem isGolayComplementaryPair_iff {N : ℕ} (x y : Fin N → ℂ) :
    IsGolayComplementaryPair x y ↔
      ∀ τ : ℤ, τ ≠ 0 → aperiodicAutoCorr x τ + aperiodicAutoCorr y τ = 0 := Iff.rfl

/-- Positive-shift characterization of `IsGolayComplementaryPair`. -/
theorem isGolayComplementaryPair_iff_pos {N : ℕ} (x y : Fin N → ℂ) :
    IsGolayComplementaryPair x y ↔
      ∀ τ : ℤ, 0 < τ → τ < N → aperiodicAutoCorr x τ + aperiodicAutoCorr y τ = 0 := by
  rw [isGolayComplementaryPair_iff]
  constructor
  · intro h τ h0 _
    exact h τ (ne_of_gt h0)
  · intro h τ hτ
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · by_cases hlt : -τ < (N : ℤ)
      · have hpos' := h (-τ) (by omega) hlt
        have h1 : aperiodicAutoCorr x τ = star (aperiodicAutoCorr x (-τ)) := by
          rw [aperiodicAutoCorr_neg, star_star]
        have h2 : aperiodicAutoCorr y τ = star (aperiodicAutoCorr y (-τ)) := by
          rw [aperiodicAutoCorr_neg, star_star]
        rw [h1, h2, ← star_add, hpos', star_zero]
      · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
            aperiodicCrossCorr_eq_zero_of_abs_le x x (by rw [abs_of_neg hneg]; omega),
            aperiodicCrossCorr_eq_zero_of_abs_le y y (by rw [abs_of_neg hneg]; omega), add_zero]
    · by_cases hlt : τ < (N : ℤ)
      · exact h τ hpos hlt
      · rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
            aperiodicCrossCorr_eq_zero_of_abs_le x x (by rw [abs_of_pos hpos]; omega),
            aperiodicCrossCorr_eq_zero_of_abs_le y y (by rw [abs_of_pos hpos]; omega), add_zero]

/-- Complex OFDM baseband envelope $S_{\mathbf{c}}(t) = \sum_{i=0}^{N-1} c_i
e^{2\pi i (f_0 + i \Delta f) t}$. -/
noncomputable def ofdmEnvelope {N : ℕ} (f₀ df : ℝ) (c : Fin N → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin N,
    c i * Complex.exp (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((i.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ))

/-- Evaluation formula for `ofdmEnvelope`. -/
theorem ofdmEnvelope_apply {N : ℕ} (f₀ df : ℝ) (c : Fin N → ℂ) (t : ℝ) :
    ofdmEnvelope f₀ df c t =
      ∑ i : Fin N,
        c i * Complex.exp
          (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((i.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)) := rfl

/-- Trigonometric polynomial expansion of $\lvert S_{\mathbf{c}}(t) \rvert^2$ in terms of
`aperiodicAutoCorr`. -/
theorem norm_sq_ofdmEnvelope_eq {N : ℕ} (f₀ df : ℝ) (c : Fin N → ℂ) (t : ℝ) :
    ((‖ofdmEnvelope f₀ df c t‖ ^ 2 : ℝ) : ℂ) =
      aperiodicAutoCorr c 0 +
        ∑ τ ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          aperiodicAutoCorr c τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
  have hns : ((‖ofdmEnvelope f₀ df c t‖ ^ 2 : ℝ) : ℂ) =
      ofdmEnvelope f₀ df c t * star (ofdmEnvelope f₀ df c t) := by
    change ((‖ofdmEnvelope f₀ df c t‖ ^ 2 : ℝ) : ℂ) =
      ofdmEnvelope f₀ df c t * starRingEnd ℂ (ofdmEnvelope f₀ df c t)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hns]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ofdmEnvelope_apply, aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite]
  · have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Ioo]; omega
    have hsplit :
        aperiodicAutoCorr c 0 +
          ∑ τ ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
            aperiodicAutoCorr c τ *
              Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) =
        ∑ τ ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          aperiodicAutoCorr c τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp
    rw [hsplit, ofdmEnvelope_apply, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hprod :
        (∑ u : Fin N, ∑ v : Fin N,
          c u * Complex.exp
            (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((u.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)) *
          star (c v * Complex.exp
            (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((v.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)))) =
        ∑ uv : Fin N × Fin N,
          c uv.1 * star (c uv.2) *
            Complex.exp
              (-2 * Real.pi * Complex.I * (((uv.2.1 : ℤ) - (uv.1.1 : ℤ) : ℤ) : ℂ) *
                (df : ℂ) * (t : ℂ)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [star_mul']
      have hsc : star (Complex.exp
          (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((v.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ))) =
          Complex.exp
            (-(2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((v.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ))) := by
        change starRingEnd ℂ (Complex.exp _) = Complex.exp _
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hsc]
      have hmul :
          c u * Complex.exp
            (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((u.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)) *
          (star (c v) * Complex.exp
            (-(2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((v.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)))) =
          c u * star (c v) *
            (Complex.exp
              (2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((u.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)) *
             Complex.exp
              (-(2 * Real.pi * Complex.I *
                ((f₀ : ℂ) + ((v.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ)))) := by
        ring
      rw [hmul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hprod]
    have hmaps : ∀ uv ∈ (Finset.univ : Finset (Fin N × Fin N)),
        (uv.2.1 : ℤ) - (uv.1.1 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      intro uv _
      simp only [Finset.mem_Ioo]
      have h1 : uv.1.1 < N := uv.1.isLt
      have h2 : uv.2.1 < N := uv.2.isLt
      omega
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N × Fin N)))
      (t := Finset.Ioo (-(N : ℤ)) (N : ℤ))
      (g := fun uv : Fin N × Fin N ↦ (uv.2.1 : ℤ) - (uv.1.1 : ℤ)) hmaps]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite, Finset.sum_mul, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rw [h]
    · simp

/-- Peak-to-mean envelope power ratio (PMEPR) of a length-$N$ complex sequence at carrier
frequency $f_0$ and subcarrier spacing $\Delta f$. -/
noncomputable def pmepr {N : ℕ} (f₀ df : ℝ) (c : Fin N → ℂ) : ℝ :=
  sSup {x : ℝ | ∃ t : ℝ, 0 ≤ df * t ∧ df * t ≤ 1 ∧ x = ‖ofdmEnvelope f₀ df c t‖ ^ 2 / (N : ℝ)}

/-- Definitional formula for `pmepr`. -/
theorem pmepr_def {N : ℕ} (f₀ df : ℝ) (c : Fin N → ℂ) :
    pmepr f₀ df c =
      sSup {x : ℝ | ∃ t : ℝ, 0 ≤ df * t ∧ df * t ≤ 1 ∧
        x = ‖ofdmEnvelope f₀ df c t‖ ^ 2 / (N : ℝ)} := rfl

end Papers.arxiv_2308_06690
