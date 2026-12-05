module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.BoundaryDensity
public import Papers.arxiv_2312_15775.FreeMomentum

/-!
# Point-Interaction Momentum Operators and Self-Adjoint Extension Classification

Formalization of the minimal/maximal momentum pair $(\mathfrak{D}_{\min}, \mathfrak{D}_{\max})$
with $\mathfrak{D}_{\min}^* = \mathfrak{D}_{\max}$ and the circle family $\mathfrak{D}_\alpha$
($\alpha \in [0, 2\pi)$) of self-adjoint point-interaction extensions on $L^2(\mathbb{R};
\mathbb{C})$ from Section 2 of `arXiv:2312.15775v1`.

## Main declarations

* `Papers.«arxiv-2312.15775».maxMomentum`, `Papers.«arxiv-2312.15775».minMomentum`,
  `Papers.«arxiv-2312.15775».adjoint_minMomentum_eq_maxMomentum`.
* `Papers.«arxiv-2312.15775».pointMomentum`, `Papers.«arxiv-2312.15775».pointBeta`,
  `Papers.«arxiv-2312.15775».pointGreen`, `Papers.«arxiv-2312.15775».pointResolventCLM`,
  `Papers.«arxiv-2312.15775».isSelfAdjoint_pointMomentum`,
  `Papers.«arxiv-2312.15775».pointMomentum_subInv_eq`,
  `Papers.«arxiv-2312.15775».pointMomentum_eq_iff`,
  `Papers.«arxiv-2312.15775».pointMomentum_eq_iff_of_mem_Ico`,
  `Papers.«arxiv-2312.15775».isSelfAdjoint_extension_minMomentum_iff`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 2,
  lines 132–178): equation `(2.4)` and Theorem `thm2.1` (`(2.5)`–`(2.8)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology LinearPMap

private lemma exp_I_mul_mul_star (α : ℝ) :
    Complex.exp (I * α) * star (Complex.exp (I * α)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I, ← Complex.exp_add]

private def restrictMaxMomentum (D : Submodule ℂ L2Real) (hD : D ≤ h1SplitSubmodule) :
    L2Real →ₗ.[ℂ] L2Real :=
  ⟨D, { toFun := fun ψ ↦ I • splitWeakDeriv ⟨(ψ : L2Real), hD ψ.2⟩
        map_add' := fun ψ₁ ψ₂ ↦ show I • splitWeakDeriv _ = _ + _ by
          rw [show (⟨((ψ₁ + ψ₂ : D) : L2Real), hD (ψ₁ + ψ₂).2⟩ : h1SplitSubmodule) =
            ⟨(ψ₁ : L2Real), hD ψ₁.2⟩ + ⟨(ψ₂ : L2Real), hD ψ₂.2⟩ from rfl, map_add, smul_add]
        map_smul' := fun c ψ ↦ show I • splitWeakDeriv _ = _ by
          rw [show (⟨((c • ψ : D) : L2Real), hD (c • ψ).2⟩ : h1SplitSubmodule) =
            c • ⟨(ψ : L2Real), hD ψ.2⟩ from rfl, map_smul, smul_comm]; rfl }⟩

/-! ### Minimal and maximal momentum operators `minMomentum`, `maxMomentum` -/

section MinMaxMomentum

/-- The maximal momentum operator `D_max ψ = i ψ'` on `L²(ℝ; ℂ)` with domain `H¹(ℝ \ {0})`. -/
@[expose] def maxMomentum : L2Real →ₗ.[ℂ] L2Real := ⟨h1SplitSubmodule, I • splitWeakDeriv⟩

/-- Domain equality `maxMomentum.domain = h1SplitSubmodule`. -/
theorem maxMomentum_domain_eq : maxMomentum.domain = h1SplitSubmodule := by rfl

@[simp, grind =] theorem mem_maxMomentum_domain_iff {ψ : L2Real} :
    ψ ∈ maxMomentum.domain ↔ ψ ∈ h1SplitSubmodule := Iff.rfl

@[simp, grind =] theorem maxMomentum_apply (ψ : maxMomentum.domain) :
    maxMomentum ψ = I • splitWeakDeriv ψ := by rfl

private lemma maxMomentum_apply_mk {ψ : L2Real} (h : ψ ∈ h1SplitSubmodule) :
    maxMomentum ⟨ψ, h⟩ = I • splitWeakDeriv ⟨ψ, h⟩ := by rfl

private def minMomentumDomain : Submodule ℂ L2Real where
  carrier := {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
    splitTraceMinus ⟨ψ, h⟩ = 0 ∧ splitTracePlus ⟨ψ, h⟩ = 0}
  zero_mem' := ⟨h1SplitSubmodule.zero_mem, by
    change splitTraceMinus 0 = 0 ∧ splitTracePlus 0 = 0; simp⟩
  add_mem' := fun {a b} ⟨h₁, h1m, h1p⟩ ⟨h₂, h2m, h2p⟩ ↦ let h12 := h1SplitSubmodule.add_mem h₁ h₂
    ⟨h12, by rw [show (⟨a + b, h12⟩ : h1SplitSubmodule) = ⟨a, h₁⟩ + ⟨b, h₂⟩ from rfl, map_add,
      h1m, h2m, add_zero], by rw [show (⟨a + b, h12⟩ : h1SplitSubmodule) = ⟨a, h₁⟩ + ⟨b, h₂⟩ from
      rfl, map_add, h1p, h2p, add_zero]⟩
  smul_mem' := fun c {a} ⟨h, hm, hp⟩ ↦ let hca := h1SplitSubmodule.smul_mem c h
    ⟨hca, by rw [show (⟨c • a, hca⟩ : h1SplitSubmodule) = c • ⟨a, h⟩ from rfl, map_smul,
      smul_eq_mul, hm, mul_zero], by rw [show (⟨c • a, hca⟩ : h1SplitSubmodule) = c • ⟨a, h⟩ from
      rfl, map_smul, smul_eq_mul, hp, mul_zero]⟩

/-- The minimal momentum operator `D_min` on `L²(ℝ; ℂ)`, restricting `maxMomentum` to functions in
`H¹(ℝ \ {0})` with `ψ(-0) = 0` and `ψ(+0) = 0`. -/
def minMomentum : L2Real →ₗ.[ℂ] L2Real := restrictMaxMomentum minMomentumDomain (fun _ h ↦ h.1)

@[simp, grind =] theorem mem_minMomentum_domain_iff {ψ : L2Real} : ψ ∈ minMomentum.domain ↔
    ∃ h : ψ ∈ h1SplitSubmodule, splitTraceMinus ⟨ψ, h⟩ = 0 ∧ splitTracePlus ⟨ψ, h⟩ = 0 := Iff.rfl

@[simp, grind =] theorem minMomentum_apply (ψ : minMomentum.domain) : minMomentum ψ =
    I • splitWeakDeriv ⟨(ψ : L2Real), (mem_minMomentum_domain_iff.1 ψ.2).1⟩ := by rfl

private lemma minMomentum_apply_mk {ψ : L2Real} (h : ψ ∈ h1SplitSubmodule)
    (hm : splitTraceMinus ⟨ψ, h⟩ = 0) (hp : splitTracePlus ⟨ψ, h⟩ = 0) :
    minMomentum ⟨ψ, ⟨h, hm, hp⟩⟩ = I • splitWeakDeriv ⟨ψ, h⟩ := by rfl

/-- `minMomentum ≤ freeMomentum`. -/
theorem minMomentum_le_freeMomentum : minMomentum ≤ freeMomentum :=
  ⟨fun _ ⟨hψ, hm, hp⟩ ↦ mem_h1RealSubmodule_iff_trace_eq.2 ⟨hψ, hm.trans hp.symm⟩,
    fun ⟨ψ, hψm⟩ ⟨φ, hφf⟩ hxy ↦ by
      dsimp at hxy; subst hxy
      rw [minMomentum_apply_mk hψm.1 hψm.2.1 hψm.2.2,
        freeMomentum_apply_mk (mem_freeMomentum_domain_iff.1 hφf),
        realWeakDeriv_eq_splitWeakDeriv]⟩

/-- `freeMomentum ≤ maxMomentum`. -/
theorem freeMomentum_le_maxMomentum : freeMomentum ≤ maxMomentum :=
  ⟨fun _ hψ ↦ h1RealSubmodule_le_h1SplitSubmodule (mem_freeMomentum_domain_iff.1 hψ),
    fun ⟨ψ, hψf⟩ ⟨φ, hφm⟩ hxy ↦ by
      dsimp at hxy; subst hxy
      rw [freeMomentum_apply_mk (mem_freeMomentum_domain_iff.1 hψf),
        maxMomentum_apply_mk (mem_maxMomentum_domain_iff.1 hφm),
        realWeakDeriv_eq_splitWeakDeriv]⟩

/-- `minMomentum ≤ maxMomentum`. -/
theorem minMomentum_le_maxMomentum : minMomentum ≤ maxMomentum :=
  minMomentum_le_freeMomentum.trans freeMomentum_le_maxMomentum

/-- The domain of `minMomentum` is dense in `L²(ℝ; ℂ)`. -/
theorem dense_minMomentum_domain : Dense (minMomentum.domain : Set L2Real) :=
  dense_h1SplitSubmodule_trace_zero

/-- `minMomentum` is formally symmetric. -/
theorem isFormalAdjoint_minMomentum : minMomentum.IsFormalAdjoint minMomentum := by
  rintro ⟨ψ, hψ⟩ ⟨φ, hφ⟩; have hgr := greenFormulaSplit ⟨φ, hφ.1⟩ ⟨ψ, hψ.1⟩
  simp only [hψ.2.1, hψ.2.2, hφ.2.1, hφ.2.2, zero_mul, sub_self, mul_zero, sub_eq_zero] at hgr
  exact hgr.symm

/-- **Adjoint identity `(D_min)† = D_max`**: the Hilbert adjoint of `minMomentum` equals
`maxMomentum`. -/
theorem adjoint_minMomentum_eq_maxMomentum : minMomentum† = maxMomentum := by
  have hle : maxMomentum ≤ minMomentum† := LinearPMap.IsFormalAdjoint.le_adjoint
    dense_minMomentum_domain fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ ↦ by
      have hgr := greenFormulaSplit ⟨φ, mem_maxMomentum_domain_iff.1 hφ⟩ ⟨ψ, hψ.1⟩
      simp only [hψ.2.1, hψ.2.2, star_zero, mul_zero, sub_self] at hgr
      rw [minMomentum_apply_mk hψ.1 hψ.2.1 hψ.2.2, maxMomentum_apply_mk
        (mem_maxMomentum_domain_iff.1 hφ)]; exact (sub_eq_zero.1 hgr).symm
  refine le_antisymm (LinearPMap.le_of_eqLocus_ge fun φ hφ ↦ ?_) hle
  set η : L2Real := minMomentum† ⟨φ, hφ⟩
  have hweak : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑φ) (⇑((-I) • η)) 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      ((Lp.memLp φ).locallyIntegrable one_le_two).locallyIntegrableOn _,
      ((Lp.memLp ((-I) • η)).locallyIntegrable one_le_two).locallyIntegrableOn _, fun χ ↦ ?_⟩
    let ψ_fn : ℝ → ℂ := fun t ↦ ((χ : ℝ → ℝ) t : ℂ)
    let dψ_fn : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv (⇑χ : ℝ → ℝ) t)
    have hψ_mem : MemLp ψ_fn 2 volume := (Complex.continuous_ofReal.comp
      χ.continuous).memLp_of_hasCompactSupport (χ.hasCompactSupport.comp_left rfl)
    have hdψ_mem : MemLp dψ_fn 2 volume := (Complex.continuous_ofReal.comp
      (χ.contDiff.continuous_deriv (by simp))).memLp_of_hasCompactSupport
      (χ.hasCompactSupport.deriv.comp_left rfl)
    have hd_off : ∀ t ∈ (∅ : Set ℝ)ᶜ, HasDerivAt ψ_fn (dψ_fn t) t := fun t _ ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((χ.contDiff.differentiable (by simp) t).hasDerivAt)
    have hψ_real : hψ_mem.toLp ψ_fn ∈ h1RealSubmodule := isInH1Real_of_hasDerivAt_off_countable
      hψ_mem hdψ_mem (Complex.continuous_ofReal.comp χ.continuous) countable_empty hd_off
    have hχ0 : (χ : ℝ → ℝ) 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun h0 ↦ absurd (χ.tsupport_subset h0) (by simp)
    have hrep0 : realRep ⟨hψ_mem.toLp ψ_fn, hψ_real⟩ 0 = 0 := by
      rw [realRep_eq_of_continuous_ae_eq _ (Complex.continuous_ofReal.comp χ.continuous)
        hψ_mem.coeFn_toLp 0]; simp [hχ0]
    have hψ_min : hψ_mem.toLp ψ_fn ∈ minMomentum.domain := ⟨h1RealSubmodule_le_h1SplitSubmodule
      hψ_real, (splitTraceMinus_eq_realRep_zero ⟨_, hψ_real⟩).trans hrep0,
      (splitTracePlus_eq_realRep_zero ⟨_, hψ_real⟩).trans hrep0⟩
    have hadj := LinearPMap.adjoint_isFormalAdjoint dense_minMomentum_domain ⟨φ, hφ⟩ ⟨_, hψ_min⟩
    have hL : ⟪minMomentum ⟨hψ_mem.toLp ψ_fn, hψ_min⟩, φ⟫_ℂ =
        ∫ t : ℝ, (⇑φ : ℝ → ℂ) t * ((-I) * dψ_fn t) := by
      rw [minMomentum_apply, show splitWeakDeriv ⟨hψ_mem.toLp ψ_fn, hψ_min.1⟩ = hdψ_mem.toLp dψ_fn
        by rw [← realWeakDeriv_eq_splitWeakDeriv ⟨_, hψ_real⟩]; exact
          realWeakDeriv_of_hasDerivAt_off_countable hψ_mem hdψ_mem
            (Complex.continuous_ofReal.comp χ.continuous) countable_empty hd_off,
        ← integral_mul_star_eq_inner]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul I (hdψ_mem.toLp dψ_fn), hdψ_mem.coeFn_toLp] with t h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, star_mul, Complex.star_def, Complex.conj_I]
      simp only [dψ_fn, Complex.conj_ofReal]; ring
    have hR : ⟪hψ_mem.toLp ψ_fn, η⟫_ℂ = ∫ t : ℝ, (⇑η : ℝ → ℂ) t * ψ_fn t := by
      rw [← integral_mul_star_eq_inner]
      exact MeasureTheory.integral_congr_ae (hψ_mem.coeFn_toLp.mono fun t ht ↦ by
        dsimp; rw [ht]; simp [ψ_fn])
    have heq_int := congrArg (fun w : ℂ ↦ I * w) (hL.symm.trans ((by
      rw [← inner_conj_symm (minMomentum ⟨_, hψ_min⟩), ← hadj, inner_conj_symm] :
      ⟪minMomentum ⟨hψ_mem.toLp ψ_fn, hψ_min⟩, φ⟫_ℂ = ⟪hψ_mem.toLp ψ_fn, η⟫_ℂ).trans hR))
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul] at heq_int
    refine (MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)).trans (heq_int.trans ?_)
    · rw [show lineDeriv ℝ (χ : ℝ → ℝ) t 1 = deriv (⇑χ : ℝ → ℝ) t from
        ((χ.contDiff.differentiable (by simp) t)).lineDeriv_eq_fderiv.trans rfl, Complex.real_smul]
      linear_combination ((⇑φ : ℝ → ℂ) t * ((deriv (⇑χ : ℝ → ℝ) t : ℝ) : ℂ)) * Complex.I_mul_I
    · rw [← MeasureTheory.integral_neg]; refine (MeasureTheory.integral_congr_ae
        ((Lp.coeFn_smul (-I) η).mono fun t ht ↦ ?_)).symm
      rw [Complex.real_smul, ht, Pi.smul_apply, smul_eq_mul]; dsimp [ψ_fn]; ring
  have hφ_split : φ ∈ h1SplitSubmodule := by
    rw [mem_h1SplitSubmodule_iff, isInH1Split_iff]; exact ⟨(-I) • η, hweak⟩
  exact ⟨hφ, mem_maxMomentum_domain_iff.2 hφ_split,
    (hle.2 (x := ⟨φ, mem_maxMomentum_domain_iff.2 hφ_split⟩) (y := ⟨φ, hle.1 hφ_split⟩) rfl).symm⟩

end MinMaxMomentum

/-! ### Point-interaction operators `pointMomentum α`, resolvent, and classification -/

section PointMomentum

private def pointMomentumDomain (α : ℝ) : Submodule ℂ L2Real where
  carrier := {ψ : L2Real | ∃ h : ψ ∈ h1SplitSubmodule,
    splitTracePlus ⟨ψ, h⟩ = Complex.exp (I * α) * splitTraceMinus ⟨ψ, h⟩}
  zero_mem' := ⟨h1SplitSubmodule.zero_mem, by
    change splitTracePlus 0 = Complex.exp (I * α) * splitTraceMinus 0; simp⟩
  add_mem' := fun {a b} ⟨h₁, h1⟩ ⟨h₂, h2⟩ ↦ ⟨h1SplitSubmodule.add_mem h₁ h₂, by
    rw [show (⟨a + b, h1SplitSubmodule.add_mem h₁ h₂⟩ : h1SplitSubmodule) = ⟨a, h₁⟩ + ⟨b, h₂⟩
      from rfl, map_add, map_add, h1, h2]; ring⟩
  smul_mem' := fun c {a} ⟨h, htr⟩ ↦ ⟨h1SplitSubmodule.smul_mem c h, by
    rw [show (⟨c • a, h1SplitSubmodule.smul_mem c h⟩ : h1SplitSubmodule) = c • ⟨a, h⟩ from rfl,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, htr]; ring⟩

/-- The point-interaction momentum operator `D_α` (`α : ℝ`) on `L²(ℝ; ℂ)`, restricting
`maxMomentum` to `{ψ ∈ H¹(ℝ \ {0}) | ψ(+0) = exp(i α) ψ(-0)}`. -/
def pointMomentum (α : ℝ) : L2Real →ₗ.[ℂ] L2Real :=
  restrictMaxMomentum (pointMomentumDomain α) (fun _ h ↦ h.1)

@[simp, grind =] theorem mem_pointMomentum_domain_iff (α : ℝ) {ψ : L2Real} :
    ψ ∈ (pointMomentum α).domain ↔ ∃ h : ψ ∈ h1SplitSubmodule,
      splitTracePlus ⟨ψ, h⟩ = Complex.exp (I * α) * splitTraceMinus ⟨ψ, h⟩ := Iff.rfl

@[simp, grind =] theorem pointMomentum_apply (α : ℝ) (ψ : (pointMomentum α).domain) :
    pointMomentum α ψ =
      I • splitWeakDeriv ⟨(ψ : L2Real), (mem_pointMomentum_domain_iff α).1 ψ.2 |>.1⟩ := by rfl

/-- Evaluation of `pointMomentum α` using any `h : (ψ : L2Real) ∈ h1SplitSubmodule` witness. -/
theorem pointMomentum_apply_h1 (α : ℝ) (ψ : (pointMomentum α).domain)
    (h : (ψ : L2Real) ∈ h1SplitSubmodule) :
    pointMomentum α ψ = I • splitWeakDeriv ⟨(ψ : L2Real), h⟩ := by
  rw [pointMomentum_apply]

private lemma pointMomentum_apply_mk (α : ℝ) {ψ : L2Real} (h : ψ ∈ h1SplitSubmodule)
    (htr : splitTracePlus ⟨ψ, h⟩ = Complex.exp (I * α) * splitTraceMinus ⟨ψ, h⟩) :
    pointMomentum α ⟨ψ, ⟨h, htr⟩⟩ = I • splitWeakDeriv ⟨ψ, h⟩ := by rfl

/-- Every `pointMomentum α` extends `minMomentum`. -/
theorem minMomentum_le_pointMomentum (α : ℝ) : minMomentum ≤ pointMomentum α :=
  ⟨fun _ ⟨hψ, hm, hp⟩ ↦ (mem_pointMomentum_domain_iff α).2 ⟨hψ, by rw [hm, hp, mul_zero]⟩,
    fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ hxy ↦ by dsimp at hxy; subst hxy; rw [minMomentum_apply_mk hψ.1
      hψ.2.1 hψ.2.2, pointMomentum_apply_mk α hφ.1 hφ.2]⟩

/-- Every `pointMomentum α` is a restriction of `maxMomentum`. -/
theorem pointMomentum_le_maxMomentum (α : ℝ) : pointMomentum α ≤ maxMomentum :=
  ⟨fun _ hψ ↦ mem_maxMomentum_domain_iff.2 ((mem_pointMomentum_domain_iff α).1 hψ).1,
    fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ hxy ↦ by dsimp at hxy; subst hxy; rw [pointMomentum_apply_mk α hψ.1 hψ.2,
      maxMomentum_apply_mk (mem_maxMomentum_domain_iff.1 hφ)]⟩

/-- At `α = 0`, `pointMomentum 0` equals `freeMomentum`. -/
theorem pointMomentum_zero : pointMomentum 0 = freeMomentum := LinearPMap.ext
  (by ext ψ; rw [mem_pointMomentum_domain_iff, mem_freeMomentum_domain_iff,
    mem_h1RealSubmodule_iff_trace_eq]; simp [eq_comm]) fun ψ hψ hφ ↦ by
    have hψ' := (mem_pointMomentum_domain_iff 0).1 hψ
    have hφ' := mem_freeMomentum_domain_iff.1 hφ
    change pointMomentum 0 ⟨ψ, hψ'.1, hψ'.2⟩ = freeMomentum ⟨ψ, hφ'⟩
    rw [pointMomentum_apply_mk 0 hψ'.1 hψ'.2, freeMomentum_apply_mk hφ',
      realWeakDeriv_eq_splitWeakDeriv]

/-- `pointMomentum` is `2π`-periodic in `α`. -/
theorem pointMomentum_add_two_pi (α : ℝ) : pointMomentum (α + 2 * Real.pi) = pointMomentum α := by
  have hexp : Complex.exp (I * ((α + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (I * (α : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  refine LinearPMap.ext (by ext ψ; simp_rw [mem_pointMomentum_domain_iff, hexp]) fun ψ hψ hφ ↦ ?_
  have hψ' := (mem_pointMomentum_domain_iff (α + 2 * Real.pi)).1 hψ
  have hφ' := (mem_pointMomentum_domain_iff α).1 hφ
  change pointMomentum (α + 2 * Real.pi) ⟨ψ, hψ'.1, hψ'.2⟩ = pointMomentum α ⟨ψ, hφ'.1, hφ'.2⟩
  rw [pointMomentum_apply_mk (α + 2 * Real.pi) hψ'.1 hψ'.2, pointMomentum_apply_mk α hφ'.1 hφ'.2]

/-- The domain of `pointMomentum α` is dense in `L²(ℝ; ℂ)`. -/
theorem dense_pointMomentum_domain (α : ℝ) : Dense ((pointMomentum α).domain : Set L2Real) := by
  refine (dense_h1SplitSubmodule_ker_two_trace 0 0).mono fun ψ h ↦ ?_
  obtain ⟨hψ, hm, hp⟩ := h; exact (mem_pointMomentum_domain_iff α).2 ⟨hψ, by
    rw [show splitTracePlus ⟨ψ, hψ⟩ = 0 from hp, show splitTraceMinus ⟨ψ, hψ⟩ = 0 from hm,
      mul_zero]⟩

/-- Every `pointMomentum α` is formally symmetric. -/
theorem isFormalAdjoint_pointMomentum (α : ℝ) :
    (pointMomentum α).IsFormalAdjoint (pointMomentum α) := by
  rintro ⟨ψ, hψ⟩ ⟨φ, hφ⟩; have hgr := greenFormulaSplit ⟨φ, hφ.1⟩ ⟨ψ, hψ.1⟩; rw [hψ.2, hφ.2] at hgr
  rw [show (Complex.exp (I * α) * splitTraceMinus ⟨φ, hφ.1⟩) * star (Complex.exp (I * α) *
      splitTraceMinus ⟨ψ, hψ.1⟩) = splitTraceMinus ⟨φ, hφ.1⟩ * star (splitTraceMinus ⟨ψ, hψ.1⟩) by
    rw [star_mul, show (Complex.exp (I * α) * splitTraceMinus ⟨φ, hφ.1⟩) *
      (star (splitTraceMinus ⟨ψ, hψ.1⟩) * star (Complex.exp (I * α))) =
      (Complex.exp (I * α) * star (Complex.exp (I * α))) *
      (splitTraceMinus ⟨φ, hφ.1⟩ * star (splitTraceMinus ⟨ψ, hψ.1⟩)) by ring,
      exp_I_mul_mul_star, one_mul],
    sub_self, mul_zero, sub_eq_zero] at hgr; exact hgr.symm

/-- Boundary coefficient `β(z, α) = i(1 - e^{-iα}) θ(Im z) + i(e^{iα} - 1) θ(-Im z)` appearing
in the resolvent kernel of `pointMomentum α`, totalized to `0` on `z.im = 0`. -/
@[expose] def pointBeta (z : ℂ) (α : ℝ) : ℂ := if 0 < z.im then I * (1 - Complex.exp (-I * α))
  else if z.im < 0 then I * (Complex.exp (I * α) - 1) else 0

/-- Definitional unfolding of `pointBeta`. -/
theorem pointBeta_def (z : ℂ) (α : ℝ) : pointBeta z α = if 0 < z.im then
    I * (1 - Complex.exp (-I * α)) else if z.im < 0 then I * (Complex.exp (I * α) - 1) else 0 := rfl

@[simp, grind =] theorem pointBeta_apply_pos {z : ℂ} (hz : 0 < z.im) (α : ℝ) :
    pointBeta z α = I * (1 - Complex.exp (-I * α)) := by simp [pointBeta_def, hz]

@[simp, grind =] theorem pointBeta_apply_neg {z : ℂ} (hz : z.im < 0) (α : ℝ) :
    pointBeta z α = I * (Complex.exp (I * α) - 1) := by simp [pointBeta_def, hz, not_lt.2 hz.le]

@[simp, grind =] theorem pointBeta_apply_im_eq_zero {z : ℂ} (hz : z.im = 0) (α : ℝ) :
    pointBeta z α = 0 := by simp [pointBeta_def, hz]

/-- Conjugate symmetry `star (β(star z, α)) = β(z, α)`. -/
theorem star_pointBeta_conj (z : ℂ) (α : ℝ) : star (pointBeta (star z) α) = pointBeta z α := by
  have hc (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) := by
    simpa only [Complex.star_def] using (Complex.exp_conj w).symm
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [pointBeta_apply_pos (by simp [hz] : 0 < (star z).im), pointBeta_apply_neg hz, star_mul,
      star_sub, star_one, hc]; simp [Complex.conj_I]; ring
  · simp [hz]
  · rw [pointBeta_apply_neg (by simp [hz] : (star z).im < 0), pointBeta_apply_pos hz, star_mul,
      star_sub, star_one, hc]; simp [Complex.conj_I]; ring

/-- Resolvent kernel `G_z(x, y; α) = g_z(x - y) + g_z(x) β(z, α) star (g_{star z}(y))` for
`pointMomentum α`. -/
@[expose] def pointGreen (z : ℂ) (α : ℝ) (x y : ℝ) : ℂ :=
  freeGreen z (x - y) + freeGreen z x * pointBeta z α * star (freeGreen (star z) y)

/-- Definitional unfolding of `pointGreen`. -/
theorem pointGreen_def (z : ℂ) (α : ℝ) (x y : ℝ) : pointGreen z α x y =
    freeGreen z (x - y) + freeGreen z x * pointBeta z α * star (freeGreen (star z) y) := rfl

/-- The bounded resolvent `(pointMomentum α - z I)⁻¹` on `L²(ℝ; ℂ)`, constructed as an explicit
rank-one perturbation of `freeResolventCLM z`. -/
def pointResolventCLM (z : ℂ) (α : ℝ) : L2Real →L[ℂ] L2Real := freeResolventCLM z +
    pointBeta z α • ContinuousLinearMap.smulRight (innerSL ℂ (freeGreenLp (star z))) (freeGreenLp z)

/-- Almost-everywhere integral representation of `pointResolventCLM z α` with kernel
`pointGreen z α`. -/
theorem pointResolventCLM_apply_ae (z : ℂ) (α : ℝ) (h : L2Real) :
    ((pointResolventCLM z α h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, pointGreen z α x y * (h : ℝ → ℂ) y := by
  let S : L2Real :=
    ContinuousLinearMap.smulRight (innerSL ℂ (freeGreenLp (star z))) (freeGreenLp z) h
  filter_upwards [Lp.coeFn_add (freeResolventCLM z h) (pointBeta z α • S),
    Lp.coeFn_smul (pointBeta z α) S, Lp.coeFn_smul (⟪freeGreenLp (star z), h⟫_ℂ) (freeGreenLp z),
    freeResolventCLM_apply_ae z h, coeFn_freeGreenLp z] with x hx1 hx2 hx3 hx4 hx5
  change (freeResolventCLM z h + pointBeta z α • S : L2Real) x = _
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, show S = ⟪freeGreenLp (star z), h⟫_ℂ •
    freeGreenLp z from rfl, hx4, hx3, Pi.smul_apply, smul_eq_mul, hx5,
    inner_freeGreenLp_star_eq]
  have hint_star := ((memLp_freeGreen (star z)).star).integrable_mul (Lp.memLp h)
  rw [show pointBeta z α * ((∫ y : ℝ, star (freeGreen (star z) y) * (h : ℝ → ℂ) y) *
      freeGreen z x) = (freeGreen z x * pointBeta z α) * ∫ y : ℝ, star (freeGreen (star z) y) *
      (h : ℝ → ℂ) y by ring, ← MeasureTheory.integral_const_mul,
    ← integral_add (integrable_freeGreen_sub_mul z h x)
      ((hint_star.const_mul (freeGreen z x * pointBeta z α)).congr (.of_forall fun y ↦ by
        dsimp only [Pi.mul_apply, Pi.star_apply]))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [pointGreen_def]; ring)

/-- For nonreal `z` and any `α : ℝ`, `pointResolventCLM z α` maps `L²(ℝ; ℂ)` into the domain of
`pointMomentum α`. -/
theorem pointResolventCLM_mem_domain {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (h : L2Real) :
    pointResolventCLM z α h ∈ (pointMomentum α).domain := by
  let ψ₀ : L2Real := freeResolventCLM z h
  let hψ₀ := h1RealSubmodule_le_h1SplitSubmodule (freeResolventCLM_mem_domain hz h)
  let c : ℂ := pointBeta z α * ⟪freeGreenLp (star z), h⟫_ℂ
  have hpt : pointResolventCLM z α h = ψ₀ + c • freeGreenLp z := by
    change ψ₀ + pointBeta z α • (⟪freeGreenLp (star z), h⟫_ℂ • freeGreenLp z) = _; rw [smul_smul]
  have hmem_split : pointResolventCLM z α h ∈ h1SplitSubmodule := by
    rw [hpt]; exact h1SplitSubmodule.add_mem hψ₀ (h1SplitSubmodule.smul_mem c
      (freeGreenLp_mem_h1Split hz))
  refine ⟨hmem_split, ?_⟩; have hr := freeResolventCLM_realRep_zero hz h
  rw [show ∫ y : ℝ, freeGreen z (-y) * (h : ℝ → ℂ) y = ⟪freeGreenLp (star z), h⟫_ℂ by
    rw [inner_freeGreenLp_star_eq]; exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [star_freeGreen_conj])] at hr
  rw [show (⟨pointResolventCLM z α h, hmem_split⟩ : h1SplitSubmodule) = ⟨ψ₀, hψ₀⟩ + c •
      ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from Subtype.ext hpt, map_add, map_smul, map_add,
    map_smul, smul_eq_mul, smul_eq_mul, (splitTraceMinus_eq_realRep_zero ⟨ψ₀,
      freeResolventCLM_mem_domain hz h⟩).trans hr, (splitTracePlus_eq_realRep_zero ⟨ψ₀,
      freeResolventCLM_mem_domain hz h⟩).trans hr, freeGreenLp_traceMinus hz,
    freeGreenLp_tracePlus hz]
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [hneg, not_lt.2 hneg.le, ↓reduceIte, mul_zero, add_zero]; dsimp only [c]
    rw [pointBeta_apply_neg hneg]; linear_combination
      -(Complex.exp (I * α) - 1) * ⟪freeGreenLp (star z), h⟫_ℂ * Complex.I_mul_I
  · simp only [hpos, not_lt.2 hpos.le, ↓reduceIte, mul_zero, add_zero]; dsimp only [c]
    rw [pointBeta_apply_pos hpos]; have hexp : Complex.exp (I * α) * Complex.exp (-I * α) = 1 :=
      by rw [← Complex.exp_add]; simp
    linear_combination -Complex.exp (I * α) * ⟪freeGreenLp (star z), h⟫_ℂ *
      (1 - Complex.exp (-I * α)) * Complex.I_mul_I - ⟪freeGreenLp (star z), h⟫_ℂ * hexp

/-- Right-inverse identity `(pointMomentum α - z I) (pointResolventCLM z α h) = h` for nonreal
`z`. -/
theorem pointMomentum_apply_pointResolventCLM_sub {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (h : L2Real) :
    pointMomentum α ⟨pointResolventCLM z α h, pointResolventCLM_mem_domain hz α h⟩ -
        z • pointResolventCLM z α h = h := by
  have hmem₀ := mem_freeMomentum_domain_iff.1 (freeResolventCLM_mem_domain hz h)
  let c : ℂ := pointBeta z α * ⟪freeGreenLp (star z), h⟫_ℂ
  have hpt : pointResolventCLM z α h = freeResolventCLM z h + c • freeGreenLp z := by
    change freeResolventCLM z h + pointBeta z α • (⟪freeGreenLp (star z), h⟫_ℂ • freeGreenLp z) = _
    rw [smul_smul]
  rw [pointMomentum_apply, show (⟨pointResolventCLM z α h, (pointResolventCLM_mem_domain hz α h).1⟩
      : h1SplitSubmodule) = ⟨freeResolventCLM z h, h1RealSubmodule_le_h1SplitSubmodule hmem₀⟩ +
      c • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from Subtype.ext hpt, map_add, map_smul,
    smul_add, smul_comm I c, splitWeakDeriv_freeGreenLp hz, smul_smul, smul_smul,
    show (c * I) * (-I * z) = c * z by linear_combination -c * z * Complex.I_mul_I]
  have hfree := freeMomentum_apply_freeResolventCLM_sub hz h
  rw [freeMomentum_apply_mk hmem₀,
    realWeakDeriv_eq_splitWeakDeriv ⟨_, hmem₀⟩] at hfree
  rw [hpt, smul_add, smul_smul z c, mul_comm z c]; linear_combination (norm := module) hfree

/-- **Self-adjointness of `pointMomentum α`** for every `α : ℝ`. -/
theorem isSelfAdjoint_pointMomentum (α : ℝ) : IsSelfAdjoint (pointMomentum α) := by
  refine isSelfAdjoint_of_surjective_sub_smul (pointMomentum α) (isFormalAdjoint_pointMomentum α)
    (z := I) (by simp) (fun h ↦ ⟨⟨pointResolventCLM I α h, pointResolventCLM_mem_domain (by simp)
      α h⟩, pointMomentum_apply_pointResolventCLM_sub (by simp) α h⟩) ?_
  intro h; have hstar : (star I).im ≠ 0 := by simp
  exact ⟨⟨pointResolventCLM (star I) α h, pointResolventCLM_mem_domain hstar α h⟩,
    pointMomentum_apply_pointResolventCLM_sub hstar α h⟩

/-- For nonreal `z` and any `α : ℝ`, `(pointMomentum α - z I)⁻¹ = pointResolventCLM z α`. -/
theorem pointMomentum_subInv_eq {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    (pointMomentum α).subInv z = pointResolventCLM z α :=
  subInv_eq_of_rightInverse ((isSelfAdjoint_pointMomentum α).mem_resolventSet_of_im_ne_zero hz)
    (pointResolventCLM z α) (pointResolventCLM_mem_domain hz α)
    (pointMomentum_apply_pointResolventCLM_sub hz α)

/-- Equality criterion `pointMomentum α = pointMomentum β ↔ exp(i α) = exp(i β)`. -/
theorem pointMomentum_eq_iff (α β : ℝ) :
    pointMomentum α = pointMomentum β ↔ Complex.exp (I * α) = Complex.exp (I * β) := by
  constructor
  · intro heq; have hI : (I : ℂ).im ≠ 0 := by simp
    let g := freeGreenLp (-I); let ψ := pointResolventCLM I α g
    have hψα : ψ ∈ (pointMomentum α).domain := pointResolventCLM_mem_domain hI α g
    have hψβ : ψ ∈ (pointMomentum β).domain := by rwa [← heq]
    have hfree_m := h1RealSubmodule_le_h1SplitSubmodule (freeResolventCLM_mem_domain hI g)
    have htr_m : splitTraceMinus ⟨ψ, hψα.1⟩ = ⟪g, g⟫_ℂ * Complex.exp (-I * α) := by
      have h0 : splitTraceMinus ⟨freeResolventCLM I g, hfree_m⟩ = ⟪g, g⟫_ℂ := by
        have hgs : freeGreenLp (star I) = g := by simp [g, Complex.conj_I]
        rw [splitTraceMinus_eq_realRep_zero ⟨_, freeResolventCLM_mem_domain hI g⟩,
          freeResolventCLM_realRep_zero hI]; conv_rhs => lhs; rw [← hgs]
        rw [inner_freeGreenLp_star_eq I g]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [star_freeGreen_conj I y])
      have hsplit : (⟨ψ, hψα.1⟩ : h1SplitSubmodule) = ⟨freeResolventCLM I g, hfree_m⟩ +
          (pointBeta I α * ⟪g, g⟫_ℂ) • ⟨freeGreenLp I, freeGreenLp_mem_h1Split hI⟩ := by
        apply Subtype.ext; change freeResolventCLM I g +
            pointBeta I α • (⟪freeGreenLp (star I), g⟫_ℂ • freeGreenLp I) = _
        have hstar : star I = -I := Complex.conj_I; rw [hstar, smul_smul]; rfl
      rw [hsplit, map_add, map_smul, smul_eq_mul, h0, freeGreenLp_traceMinus hI]
      simp only [show (0 : ℝ) < I.im by simp, ↓reduceIte,
        pointBeta_apply_pos (by simp : (0 : ℝ) < I.im)]; ring_nf; rw [Complex.I_sq]; ring
    have hg_ne : ⟪g, g⟫_ℂ ≠ 0 := inner_self_ne_zero.2 fun h0 ↦ by
      have hg := norm_freeGreen_eq (z := -I) (by simp)
      rw [show freeGreenLp (-I) = g from rfl, h0, norm_zero] at hg
      have him_pos : 0 < |(-I : ℂ).im| := abs_pos.2 (by simp)
      linarith [div_pos one_pos (Real.sqrt_pos.2 (by positivity : 0 < 2 * |(-I : ℂ).im|))]
    exact mul_right_cancel₀ (by rw [htr_m]; exact mul_ne_zero hg_ne (Complex.exp_ne_zero _))
      (hψα.2.symm.trans hψβ.2)
  · intro hexp; refine LinearPMap.ext (by
      ext ψ; rw [mem_pointMomentum_domain_iff, mem_pointMomentum_domain_iff]; simp_rw [hexp])
      fun ψ hψ hφ ↦ ?_
    have hψ' := (mem_pointMomentum_domain_iff α).1 hψ
    have hφ' := (mem_pointMomentum_domain_iff β).1 hφ
    change pointMomentum α ⟨ψ, hψ'.1, hψ'.2⟩ = pointMomentum β ⟨ψ, hφ'.1, hφ'.2⟩
    rw [pointMomentum_apply_mk α hψ'.1 hψ'.2, pointMomentum_apply_mk β hφ'.1 hφ'.2]

/-- Uniqueness of the parameter `α ∈ [0, 2π)` characterizing `pointMomentum α`. -/
theorem pointMomentum_eq_iff_of_mem_Ico {α β : ℝ} (hα : α ∈ Set.Ico 0 (2 * Real.pi))
    (hβ : β ∈ Set.Ico 0 (2 * Real.pi)) : pointMomentum α = pointMomentum β ↔ α = β := by
  rw [pointMomentum_eq_iff]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [show I * (α : ℂ) = (α : ℂ) * I by ring, show I * (β : ℂ) = (β : ℂ) * I by ring,
    Complex.exp_eq_exp_iff_exists_int] at h; obtain ⟨k, hk⟩ := h
  have hk_real : α = β + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hα.1, hβ.2] : (-1 : ℝ) < k)
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hα.2, hβ.1] : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real; exact hk_real

private lemma exists_mem_Ico_exp_I_mul_eq {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ α ∈ Set.Ico 0 (2 * Real.pi), Complex.exp (I * α) = u := by
  obtain ⟨θ, hθ, heq⟩ := Complex.norm_eq_one_iff'.1 hu; by_cases h0 : 0 ≤ θ
  · exact ⟨θ, ⟨h0, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩, by simpa [mul_comm] using heq⟩
  · refine ⟨θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [not_le.1 h0]⟩, ?_⟩
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show I * (2 * (Real.pi : ℂ)) = (2 * Real.pi : ℂ) * I by ring,
      Complex.exp_two_pi_mul_I, mul_one, mul_comm]; exact heq

/-- **Classification of all self-adjoint extensions of `minMomentum`**: a linear operator `A` on
`L²(ℝ; ℂ)` is a self-adjoint extension of `minMomentum` if and only if `A = pointMomentum α` for a
(unique) `α ∈ [0, 2π)`. -/
theorem isSelfAdjoint_extension_minMomentum_iff (A : L2Real →ₗ.[ℂ] L2Real) :
    minMomentum ≤ A ∧ IsSelfAdjoint A ↔ ∃ α ∈ Set.Ico 0 (2 * Real.pi), A = pointMomentum α := by
  refine ⟨fun ⟨hminA, hA⟩ ↦ ?_, fun ⟨α, _, h⟩ ↦ h ▸ ⟨minMomentum_le_pointMomentum α,
    isSelfAdjoint_pointMomentum α⟩⟩
  have hAmax : A ≤ maxMomentum := (LinearPMap.isSelfAdjoint_def.1 hA).symm.trans_le
    ((LinearPMap.adjoint_antitone dense_minMomentum_domain hminA).trans_eq
      adjoint_minMomentum_eq_maxMomentum)
  have hAdom : ∀ {x : L2Real}, x ∈ A.domain → x ∈ h1SplitSubmodule :=
    fun hx ↦ mem_maxMomentum_domain_iff.1 (hAmax.1 hx)
  have hpair (ψ φ : A.domain) : splitTraceMinus ⟨(ψ : L2Real), hAdom ψ.2⟩ *
      star (splitTraceMinus ⟨(φ : L2Real), hAdom φ.2⟩) = splitTracePlus ⟨(ψ : L2Real),
      hAdom ψ.2⟩ * star (splitTracePlus ⟨(φ : L2Real), hAdom φ.2⟩) := by
    have hψeq : A ψ = I • splitWeakDeriv ⟨(ψ : L2Real), hAdom ψ.2⟩ :=
      (hAmax.2 (x := ψ) (y := ⟨(ψ : L2Real), hAmax.1 ψ.2⟩) rfl).trans (maxMomentum_apply _)
    have hφeq : A φ = I • splitWeakDeriv ⟨(φ : L2Real), hAdom φ.2⟩ :=
      (hAmax.2 (x := φ) (y := ⟨(φ : L2Real), hAmax.1 φ.2⟩) rfl).trans (maxMomentum_apply _)
    have hgr := greenFormulaSplit ⟨(ψ : L2Real), hAdom ψ.2⟩ ⟨(φ : L2Real), hAdom φ.2⟩
    rw [← hψeq, ← hφeq, hA.isFormalAdjoint φ ψ, sub_self] at hgr
    exact sub_eq_zero.1 ((mul_eq_zero.1 hgr.symm).resolve_left I_ne_zero)
  have hex_nonzero : ∃ ψ₀ : A.domain, splitTraceMinus ⟨(ψ₀ : L2Real), hAdom ψ₀.2⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    have hAmin : A ≤ minMomentum := ⟨fun ψ hψ ↦ by
      have hm0 : splitTraceMinus ⟨ψ, hAdom hψ⟩ = 0 := hall ⟨ψ, hψ⟩
      have hp0_sq := hpair ⟨ψ, hψ⟩ ⟨ψ, hψ⟩
      rw [hm0, zero_mul, eq_comm, mul_star_self_eq_zero] at hp0_sq; exact ⟨hAdom hψ, hm0, hp0_sq⟩,
      fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ hxy ↦ by dsimp at hxy; subst hxy; rw [hAmax.2 (x := ⟨ψ, hψ⟩)
        (y := ⟨ψ, hAmax.1 hψ⟩) rfl, minMomentum_le_maxMomentum.2 (x := ⟨ψ, hφ⟩)
          (y := ⟨ψ, mem_maxMomentum_domain_iff.2 (mem_minMomentum_domain_iff.1 hφ).1⟩) rfl]⟩
    have hg_mem : freeGreenLp I ∈ maxMomentum.domain := freeGreenLp_mem_h1Split (by simp)
    rw [adjoint_minMomentum_eq_maxMomentum.symm.trans (LinearPMap.isSelfAdjoint_def.1
      ((le_antisymm hAmin hminA) ▸ hA))] at hg_mem
    have hg0 := (mem_minMomentum_domain_iff.1 hg_mem).2.1; rw [show (⟨freeGreenLp I,
      (mem_minMomentum_domain_iff.1 hg_mem).1⟩ : h1SplitSubmodule) = ⟨freeGreenLp I,
      freeGreenLp_mem_h1Split (by simp)⟩ from rfl, freeGreenLp_traceMinus (by simp)] at hg0
    simp only [show (0 : ℝ) < I.im by simp, ↓reduceIte] at hg0; exact I_ne_zero hg0
  obtain ⟨ψ₀, hψ₀⟩ := hex_nonzero; set m₀ := splitTraceMinus ⟨(ψ₀ : L2Real), hAdom ψ₀.2⟩
  set p₀ := splitTracePlus ⟨(ψ₀ : L2Real), hAdom ψ₀.2⟩
  have hnorm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have hnorm_eq : ‖p₀‖ = ‖m₀‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (Complex.ofReal_injective (by rw [hnorm_sq, hnorm_sq]; exact (hpair ψ₀ ψ₀).symm))
  obtain ⟨α, hα, hexp⟩ := exists_mem_Ico_exp_I_mul_eq
    (show ‖p₀ / m₀‖ = 1 by rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.2 hψ₀)])
  refine ⟨α, hα, hA.eq_of_le (isSelfAdjoint_pointMomentum α) ⟨fun ψ hψ ↦ ⟨hAdom hψ, ?_⟩,
    fun ⟨ψ, hψ⟩ ⟨φ, hφ⟩ hxy ↦ by dsimp at hxy; subst hxy; rw [hAmax.2 (x := ⟨ψ, hψ⟩)
      (y := ⟨ψ, hAmax.1 hψ⟩) rfl, (pointMomentum_le_maxMomentum α).2 (x := ⟨ψ, hφ⟩)
        (y := ⟨ψ, mem_maxMomentum_domain_iff.2 ((mem_pointMomentum_domain_iff α).1 hφ).1⟩) rfl]⟩⟩
  have h0 := hpair ⟨ψ, hψ⟩ ψ₀
  change splitTraceMinus ⟨ψ, hAdom hψ⟩ * star m₀ = splitTracePlus ⟨ψ, hAdom hψ⟩ * star p₀ at h0
  rw [show p₀ = Complex.exp (I * α) * m₀ by rw [hexp]; exact (div_mul_cancel₀ p₀ hψ₀).symm,
    star_mul] at h0
  have hc := mul_right_cancel₀ (star_ne_zero.2 hψ₀) (show splitTraceMinus ⟨ψ, hAdom hψ⟩ *
    star m₀ = (splitTracePlus ⟨ψ, hAdom hψ⟩ * star (Complex.exp (I * α))) * star m₀ by
      linear_combination h0)
  rw [show splitTracePlus ⟨ψ, hAdom hψ⟩ = Complex.exp (I * α) * (splitTracePlus ⟨ψ, hAdom hψ⟩ *
    star (Complex.exp (I * α))) by rw [mul_left_comm, exp_I_mul_mul_star, mul_one], ← hc]

end PointMomentum

end

end Papers.arxiv_2312_15775
