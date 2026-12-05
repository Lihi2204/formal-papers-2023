module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.QuasilinearEvolution.KatoPillar
public import PaperLib.Analysis.Sobolev.PeriodicBessel.FriedrichsMollifier
public import PaperLib.Analysis.Sobolev.PeriodicBessel.Helmholtz

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Periodic Sobolev Preliminaries and Semigroup Generation for Novikov Transport

Formalizes Sections 2.4–2.5 (`\label{lemma2.2}`–`\label{kato}`), the nonlocal Novikov Cauchy
problem operators (`\label{1.0.5}`, `\label{1.0.6}`, `\label{ql}`, `\label{nl}`), and Lemmas 3.1–3.5
(`\label{opA}`, `\label{pre}`, `\label{L-core}`, `\label{adm}`, `\label{L-comm}`) of
Mutlubas–Freire (`arXiv:2309.06291`).

## Main declarations

- `Papers.«arxiv-2309.06291».PeriodicSobolev`, `Papers.«arxiv-2309.06291».novikovGreenKernel`,
  `Papers.«arxiv-2309.06291».novikovGreenKernel_eq_floor`.
- `Papers.«arxiv-2309.06291».lemma2_2`, `Papers.«arxiv-2309.06291».lemma2_3_continuous`,
  `Papers.«arxiv-2309.06291».lemma2_3_contDiff`, `Papers.«arxiv-2309.06291».lemma2_4`,
  `Papers.«arxiv-2309.06291».lemma2_5_kato`.
- `Papers.«arxiv-2309.06291».transportPMap`, `Papers.«arxiv-2309.06291».l2UnitTransport`,
  `Papers.«arxiv-2309.06291».novikovOpA`, `Papers.«arxiv-2309.06291».novikovOpAY`,
  `Papers.«arxiv-2309.06291».novikovNonlocalLinear`, `Papers.«arxiv-2309.06291».novikovForcing`.
- `Papers.«arxiv-2309.06291».lemma3_2_pre`, `Papers.«arxiv-2309.06291».lemma3_3_core`,
  `Papers.«arxiv-2309.06291».lemma3_4_adm`, `Papers.«arxiv-2309.06291».lemma3_5_taylor_comm`,
  `Papers.«arxiv-2309.06291».lemma3_1_opA`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06291`):
`\label{1.0.5}`, `\label{1.0.6}`, `\label{lemma2.2}`, `\label{lemma2.3}`, `\label{lemma2.4}`,
`\label{kato}`, `\label{ql}`, `\label{nl}`, `\label{opA}`, `\label{pre}`, `\label{L-core}`,
`\label{adm}`, and `\label{L-comm}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_06291

open Filter Function MeasureTheory PeriodicBessel QuasilinearEvolution Set Topology
open TauCeti.Semigroups
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

/-! ### 1. Unit-Period Sobolev Scale `H^s(𝕊)`, Green Kernel `(1.0.6)`, and Section 2.4–2.5 -/

/-- Unit-period real Bessel–Sobolev Hilbert space `H^s(𝕊) = CircleBesselSobolev 1 s`. -/
abbrev PeriodicSobolev (s : ℝ) := CircleBesselSobolev 1 s

scoped instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Unit-period Helmholtz Green kernel `g(x)` from `(1.0.6)` (`main.tex:210-212`). -/
def novikovGreenKernel (x : ℝ) : ℝ := helmholtzGreenKernel 1 1 x

/-- Exact floor-function formula `(1.0.6)`:
`g(x) = cosh(x - ⌊x⌋ - 1/2) / (2 sinh(1/2))`. -/
theorem novikovGreenKernel_eq_floor (x : ℝ) :
    novikovGreenKernel x = Real.cosh (x - ⌊x⌋ - 1 / 2) / (2 * Real.sinh (1 / 2)) :=
  helmholtzGreenKernel_apply_unit x

/-- `novikovGreenKernel` is continuous, strictly positive, even, and `1`-periodic on `ℝ`. -/
theorem novikovGreenKernel_properties :
    Continuous novikovGreenKernel ∧ Function.Periodic novikovGreenKernel 1 ∧
      (∀ x : ℝ, novikovGreenKernel (-x) = novikovGreenKernel x) ∧
      (∀ x : ℝ, 0 < novikovGreenKernel x) :=
  ⟨continuous_helmholtzGreenKernel zero_lt_one 1, periodic_helmholtzGreenKernel 1 1,
    helmholtzGreenKernel_even 1 1, helmholtzGreenKernel_pos zero_lt_one zero_lt_one⟩

/-- Convolution representation `(Λ⁻² f)(x) = (g * f)(x) = ∫₀¹ g(x - y) f(y) dy` (`main.tex:209`). -/
theorem toPeriodicFun_helmholtzInv_eq_novikovGreenKernel_conv {s : ℝ} (hs : 1 / 2 < s)
    (f : PeriodicSobolev s) (x : ℝ) :
    toPeriodicFun 1 (by linarith : 1 / 2 < s + 2) (helmholtzInv 1 1 s one_ne_zero f) x =
      ∫ y in (0 : ℝ)..1, novikovGreenKernel (x - y) * toPeriodicFun 1 hs f y :=
  toPeriodicFun_helmholtzInv_eq_integral zero_lt_one hs f x

/-- **Lemma 2.2 (`\label{lemma2.2}`, `main.tex:462-466`).** For `r ≤ s`, `H^s(𝕊)` embeds
continuously, injectively, and densely into `H^r(𝕊)` with `‖f‖_r ≤ ‖f‖_s`; in particular, for
`0 ≤ s`, `H^s(𝕊) hookrightarrow L²(𝕊) = H⁰(𝕊)`. -/
theorem lemma2_2 {r s : ℝ} (hrs : r ≤ s) :
    Function.Injective (inclusion (T := 1) hrs) ∧
      Dense (range (inclusion (T := 1) hrs)) ∧
      (∀ f : PeriodicSobolev s, ‖inclusion hrs f‖ ≤ ‖f‖) :=
  ⟨inclusion_injective hrs, dense_range_inclusion hrs, norm_inclusion_le hrs⟩

/-- **Lemma 2.3(a) (`\label{lemma2.3}`, `main.tex:470-472`, `C⁰` Sobolev embedding).** If
`s > 1 / 2`, `H^s(𝕊)` embeds continuously and injectively into `C(AddCircle 1, ℝ)`, with
`1`-periodic continuous representatives obeying `|f(x)| ≤ c ‖f‖_s`. -/
theorem lemma2_3_continuous {s : ℝ} (hs : 1 / 2 < s) :
    Function.Injective (toContinuousMap 1 hs) ∧
      ∃ c > 0, ∀ (f : PeriodicSobolev s),
        Continuous (toPeriodicFun 1 hs f) ∧ Function.Periodic (toPeriodicFun 1 hs f) 1 ∧
          ∀ x : ℝ, |toPeriodicFun 1 hs f x| ≤ c * ‖f‖ := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_abs_toPeriodicFun_le 1 hs
  exact ⟨toContinuousMap_injective 1 hs, c, hc, fun f ↦
    ⟨continuous_toPeriodicFun 1 hs f, periodic_toPeriodicFun 1 hs f, hbd f⟩⟩

/-- **Lemma 2.3(b) (`\label{lemma2.3}`, `main.tex:471-472`, `C^m` Sobolev embedding).** If
`1 / 2 + m < s` (`m : ℕ`), every `f ∈ H^s(𝕊)` has a `C^m` `1`-periodic representative with bounded
derivatives up to order `m`. -/
theorem lemma2_3_contDiff (m : ℕ) {s : ℝ} (hs : 1 / 2 + (m : ℝ) < s) :
    ∃ c > 0, ∀ f : PeriodicSobolev s,
      ContDiff ℝ m (toPeriodicFun 1 (by linarith [m.cast_nonneg (α := ℝ)] : 1 / 2 < s) f) ∧
        Function.Periodic (toPeriodicFun 1 (by linarith [m.cast_nonneg (α := ℝ)] : 1 / 2 < s) f) 1 ∧
        ∀ k ≤ m, ∀ x : ℝ,
          |iteratedDeriv k
            (toPeriodicFun 1 (by linarith [m.cast_nonneg (α := ℝ)] : 1 / 2 < s) f) x| ≤
              c * ‖f‖ := by
  have hs_sub : 1 / 2 < s - (m : ℝ) := by linarith
  obtain ⟨c, hc, hbd⟩ := exists_pos_abs_toPeriodicFun_le 1 hs_sub
  refine ⟨c, hc, fun f ↦ ⟨contDiff_toPeriodicFun 1 (by linarith : (m : ℝ) + 1 / 2 < s) f,
    periodic_toPeriodicFun 1 _ f, fun k hkm x ↦ ?_⟩⟩
  have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  rw [congrFun (iteratedDeriv_toPeriodicFun 1 k hs_sub
    (by linarith : (s - (m : ℝ)) + (k : ℝ) ≤ s) f) x]
  exact (hbd _ x).trans (mul_le_mul_of_nonneg_left (norm_iterDerivCLM_le 1 k _ f) hc.le)

/-- **Lemma 2.4 (`\label{lemma2.4}`, `main.tex:475-479`, Banach algebra property).** If `s > 1 / 2`,
pointwise multiplication preserves `H^s(𝕊)` and satisfies `‖f g‖_s ≤ c ‖f‖_s ‖g‖_s`. -/
theorem lemma2_4 {s : ℝ} (hs : 1 / 2 < s) :
    ∃ c > 0, ∀ f g : PeriodicSobolev s,
      (∀ x : ℝ, toPeriodicFun 1 hs (mulCLM 1 hs f g) x =
        toPeriodicFun 1 hs f x * toPeriodicFun 1 hs g x) ∧
      ‖mulCLM 1 hs f g‖ ≤ c * ‖f‖ * ‖g‖ := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_norm_mulCLM_le 1 hs
  exact ⟨c, hc, fun f g ↦ ⟨toPeriodicFun_mulCLM 1 hs f g, hbd f g⟩⟩

/-- **Lemma 2.5 (`\label{kato}`, `main.tex:514-522`, Kato's quasilinear evolution theorem).** Under
hypotheses `(A1)`–`(A4)` on real Hilbert spaces `Y hookrightarrow X` with isomorphism `S : Y ≃L X`,
for every `u₀ ∈ Y` there exist a maximal existence time `maxTime u₀ > 0` and a unique solution
`sol u₀` in `C⁰([0, T), Y) ∩ C¹([0, T), X)` depending continuously on `u₀`. -/
theorem lemma2_5_kato
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι) (hι_dense : Dense (range ι))
    (S : Y ≃L[ℝ] X)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B) (hA4 : IsBiscaleLipschitz ι f) :
    ∃ (maxTime : Y → ℝ≥0∞) (sol : Y → ℝ → Y),
      (∀ u₀ : Y, 0 < maxTime u₀ ∧ IsQuasilinearSolutionOn ι A_Y f u₀ (maxTime u₀) (sol u₀)) ∧
      (∀ u₀ : Y, maxTime u₀ < ⊤ → ∀ M : ℝ, ∃ t ∈ lifespanIco (maxTime u₀), M < ‖sol u₀ t‖) ∧
      (∀ (u₀ : Y) (T₁ : ℝ≥0∞) (v : ℝ → Y),
        IsQuasilinearSolutionOn ι A_Y f u₀ T₁ v →
          T₁ ≤ maxTime u₀ ∧ EqOn v (sol u₀) (lifespanIco T₁)) ∧
      (∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' → ENNReal.ofReal T' < maxTime u₀ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
            ENNReal.ofReal T' < maxTime v₀ ∧
            ∀ t ∈ Icc 0 T',
              ‖sol v₀ t - sol u₀ t‖ < ε ∧
              ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
                (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε) :=
  exists_maximal_quasilinear_flow hι_inj hι_dense S hA1 hA2 hA3 hA4

/-! ### 2. Transport Operators `c u ∂_x` (`\label{ql}`) and Forcing `f(u)` (`\label{nl}`) -/

/-- Maximal domain in `H^t(𝕊)` of the first-order periodic transport operator `c u ∂_x` with
coefficient `u ∈ H^s(𝕊)` (`s > 3 / 2`, `1 - s ≤ t ≤ s + 1`). -/
@[expose] def transportDomain (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t)
    (ht₂ : t ≤ s + 1) (c : ℝ)
    (u : PeriodicSobolev s) : Submodule ℝ (PeriodicSobolev t) where
  carrier := {v : PeriodicSobolev t | ∃ w : PeriodicSobolev t,
    inclusion (by linarith : t - 1 ≤ t) w =
      c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t - 1)
        (by linarith : t - 1 ≤ s) u (derivCLM 1 (by linarith : (t - 1) + 1 ≤ t) v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, map_add, map_add, smul_add]⟩
  smul_mem' := by
    rintro a v ⟨w, hw⟩
    exact ⟨a • w, by rw [map_smul, hw, map_smul, map_smul, smul_comm]⟩

/-- Maximal unbounded transport operator `c u ∂_x : H^t(𝕊) →ₗ.[ℝ] H^t(𝕊)`. -/
@[expose] def transportPMap (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t) (ht₂ : t ≤ s + 1) (c : ℝ)
    (u : PeriodicSobolev s) : PeriodicSobolev t →ₗ.[ℝ] PeriodicSobolev t where
  domain := transportDomain s t hs ht₁ ht₂ c u
  toFun :=
    { toFun := fun v ↦ v.2.choose
      map_add' := fun v₁ v₂ ↦ inclusion_injective (by linarith : t - 1 ≤ t) <| by
        rw [map_add, v₁.2.choose_spec, v₂.2.choose_spec, (v₁ + v₂).2.choose_spec]
        simp [map_add, smul_add]
      map_smul' := fun a v ↦ inclusion_injective (by linarith : t - 1 ≤ t) <| by
        simp only [RingHom.id_apply]
        rw [map_smul, v.2.choose_spec, (a • v).2.choose_spec]
        simp [map_smul, smul_comm a c] }

@[simp] theorem mem_transportPMap_domain_iff (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t)
    (ht₂ : t ≤ s + 1) (c : ℝ) (u : PeriodicSobolev s) (v : PeriodicSobolev t) :
    v ∈ (transportPMap s t hs ht₁ ht₂ c u).domain ↔
      ∃ w : PeriodicSobolev t, inclusion (by linarith : t - 1 ≤ t) w =
        c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t - 1)
          (by linarith : t - 1 ≤ s) u (derivCLM 1 (by linarith : (t - 1) + 1 ≤ t) v) := by rfl

theorem inclusion_transportPMap_apply (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t)
    (ht₂ : t ≤ s + 1) (c : ℝ) (u : PeriodicSobolev s)
    (v : (transportPMap s t hs ht₁ ht₂ c u).domain) :
    inclusion (by linarith : t - 1 ≤ t) (transportPMap s t hs ht₁ ht₂ c u v) =
      c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t - 1)
        (by linarith : t - 1 ≤ s) u (derivCLM 1 (by linarith : (t - 1) + 1 ≤ t) (v : _)) :=
  v.2.choose_spec

theorem transportPMap_apply_eq_iff (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t)
    (ht₂ : t ≤ s + 1) (c : ℝ) (u : PeriodicSobolev s)
    (v : (transportPMap s t hs ht₁ ht₂ c u).domain) (w : PeriodicSobolev t) :
    transportPMap s t hs ht₁ ht₂ c u v = w ↔
      inclusion (by linarith : t - 1 ≤ t) w =
        c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t - 1)
          (by linarith : t - 1 ≤ s) u (derivCLM 1 (by linarith : (t - 1) + 1 ≤ t) (v : _)) :=
  ⟨fun h ↦ h ▸ inclusion_transportPMap_apply s t hs ht₁ ht₂ c u v,
    fun h ↦ inclusion_injective (by linarith : t - 1 ≤ t)
      ((inclusion_transportPMap_apply s t hs ht₁ ht₂ c u v).trans h.symm)⟩

/-- Every `v ∈ H^{t+1}(𝕊)` (when `1 - s ≤ t ≤ s`) belongs to the domain of `transportPMap`. -/
theorem inclusion_mem_transportPMap_domain (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t)
    (ht₂ : t ≤ s) (c : ℝ) (u : PeriodicSobolev s) (v : PeriodicSobolev (t + 1)) :
    inclusion (by linarith : t ≤ t + 1) v ∈
      (transportPMap s t hs ht₁ (by linarith) c u).domain := by
  refine ⟨c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t) ht₂ u
    (derivCLM 1 (le_rfl : t + 1 ≤ t + 1) v), ?_⟩
  ext k
  simp [coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM]

/-- `transportPMap` is a closed unbounded operator on `H^t(𝕊)`. -/
theorem isClosed_transportPMap (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t) (ht₂ : t ≤ s + 1)
    (c : ℝ) (u : PeriodicSobolev s) :
    (transportPMap s t hs ht₁ ht₂ c u).IsClosed := by
  let L₁ : PeriodicSobolev t →L[ℝ] PeriodicSobolev (t - 1) := inclusion (by linarith : t - 1 ≤ t)
  let L₂ : PeriodicSobolev t →L[ℝ] PeriodicSobolev (t - 1) :=
    c • ((mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ t - 1)
      (by linarith : t - 1 ≤ s) u).comp (derivCLM 1 (by linarith : (t - 1) + 1 ≤ t)))
  let Ψ : PeriodicSobolev t × PeriodicSobolev t →L[ℝ] PeriodicSobolev (t - 1) :=
    L₁.comp (ContinuousLinearMap.snd ℝ _ _) - L₂.comp (ContinuousLinearMap.fst ℝ _ _)
  have hgraph : ((transportPMap s t hs ht₁ ht₂ c u).graph :
      Set (PeriodicSobolev t × PeriodicSobolev t)) = Ψ ⁻¹' {0} := by
    ext ⟨v, w⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, Set.mem_singleton_iff]
    have hΨ : Ψ (v, w) = L₁ w - L₂ v := rfl
    rw [hΨ, sub_eq_zero]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl, rfl⟩
      exact (transportPMap_apply_eq_iff s t hs ht₁ ht₂ c u ⟨x, hx⟩ _).mp rfl
    · intro heq
      exact ⟨⟨v, ⟨w, heq⟩⟩, rfl,
        (transportPMap_apply_eq_iff s t hs ht₁ ht₂ c u ⟨v, ⟨w, heq⟩⟩ w).mpr heq⟩
  change IsClosed ((transportPMap s t hs ht₁ ht₂ c u).graph :
    Set (PeriodicSobolev t × PeriodicSobolev t))
  rw [hgraph]
  exact isClosed_singleton.preimage Ψ.continuous

/-- `transportPMap` is densely defined on `H^t(𝕊)` whenever `1 - s ≤ t ≤ s`. -/
theorem dense_domain_transportPMap (s t : ℝ) (hs : 3 / 2 < s) (ht₁ : 1 - s ≤ t) (ht₂ : t ≤ s)
    (c : ℝ) (u : PeriodicSobolev s) :
    Dense ((transportPMap s t hs ht₁ (by linarith) c u).domain :
      Set (PeriodicSobolev t)) :=
  (dense_range_inclusion (T := 1) (by linarith : t ≤ t + 1)).mono <| by
    rintro _ ⟨v, rfl⟩
    exact inclusion_mem_transportPMap_domain s t hs ht₁ ht₂ c u v

/-- Unit-coefficient transport operator `u ∂_x` in `L²(𝕊) = H⁰(𝕊)` (Lemma 3.2 `\label{pre}`). -/
abbrev l2UnitTransport (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev 0 →ₗ.[ℝ] PeriodicSobolev 0 :=
  transportPMap s 0 hs (by linarith) (by linarith) 1 u

/-- Principal Novikov operator `A(u) = -2 u ∂_x` in `H^{s-1}(𝕊)` (`\label{ql}`, `main.tex:528`). -/
abbrev novikovOpA (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev (s - 1) →ₗ.[ℝ] PeriodicSobolev (s - 1) :=
  transportPMap s (s - 1) hs (by linarith) (by linarith) (-2) u

theorem novikovOpA_def (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    novikovOpA s hs u = transportPMap s (s - 1) hs (by linarith) (by linarith) (-2) u := rfl

/-- Restricted continuous linear operator `A(u)|_{H^s} : H^s(𝕊) →L[ℝ] H^{s-1}(𝕊)`. -/
@[expose] def novikovOpAY (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev s →L[ℝ] PeriodicSobolev (s - 1) :=
  (-2 : ℝ) • ((mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
    (by linarith : s - 1 ≤ s) u).comp (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s)))

@[simp] theorem novikovOpAY_apply (s : ℝ) (hs : 3 / 2 < s) (u y : PeriodicSobolev s) :
    novikovOpAY s hs u y =
      (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ s - 1)
        (by linarith : s - 1 ≤ s) u (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) y) := by rfl

/-- Bounded linear operator `Λ⁻² ∂_x (I + ∂_x) : H^r(𝕊) →L[ℝ] H^r(𝕊)` factoring `f(u) = L(u²)`. -/
@[expose] def novikovNonlocalLinear (r : ℝ) : PeriodicSobolev r →L[ℝ] PeriodicSobolev r :=
  (inclusion (by linarith : r ≤ (r - 2) + 2)).comp <|
    (helmholtzInv 1 1 (r - 2) one_ne_zero).toContinuousLinearMap.comp <|
      (derivCLM 1 (by linarith : (r - 2) + 1 ≤ r - 1)).comp
        (inclusion (by linarith : r - 1 ≤ r) + derivCLM 1 (by linarith : (r - 1) + 1 ≤ r))

theorem novikovNonlocalLinear_def (r : ℝ) :
    novikovNonlocalLinear r =
      (inclusion (by linarith : r ≤ (r - 2) + 2)).comp
        ((helmholtzInv 1 1 (r - 2) one_ne_zero).toContinuousLinearMap.comp
          ((derivCLM 1 (by linarith : (r - 2) + 1 ≤ r - 1)).comp
            (inclusion (by linarith : r - 1 ≤ r) +
              derivCLM 1 (by linarith : (r - 1) + 1 ≤ r)))) := rfl

/-- Nonlocal Novikov forcing `f(u) = Λ⁻² ∂_x (u² + (u²)_x)` (`\label{nl}`, `main.tex:532`). -/
@[expose] def novikovForcing (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev s :=
  novikovNonlocalLinear s (mulCLM 1 (by linarith : 1 / 2 < s) u u)

theorem novikovForcing_def (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    novikovForcing s hs u =
      novikovNonlocalLinear s (mulCLM 1 (by linarith : 1 / 2 < s) u u) := rfl

/-- Equivalence between `f(u) = Λ⁻² ∂_x(u² + (u²)_x)` (`\label{nl}`) and
`∂_x Λ⁻²(u² + 2 u u_x)` in `(1.0.5)` (`main.tex:194`). -/
theorem novikovForcing_eq_deriv_helmholtzInv (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    novikovForcing s hs u =
      derivCLM 1 (by linarith : s + 1 ≤ (s - 1) + 2)
        (helmholtzInv 1 1 (s - 1) one_ne_zero
          (inclusion (by linarith : s - 1 ≤ s) (mulCLM 1 (by linarith : 1 / 2 < s) u u) +
            (2 : ℝ) • mulCLM 1 (by linarith : 1 / 2 < s - 1)
              (inclusion (by linarith : s - 1 ≤ s) u)
              (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u))) := by
  have hsq : derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) (mulCLM 1 (by linarith : 1 / 2 < s) u u) =
      (2 : ℝ) • mulCLM 1 (by linarith : 1 / 2 < s - 1)
        (inclusion (by linarith : s - 1 ≤ s) u)
        (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) := by
    rw [derivCLM_mulCLM 1 hs u u, mulCLM_comm 1 (by linarith : 1 / 2 < s - 1)
      (derivCLM 1 _ u) (inclusion _ u), two_smul]
  ext k
  simp only [novikovForcing, novikovNonlocalLinear, ContinuousLinearMap.comp_apply,
    FunLike.coe_add, Pi.add_apply, ContinuousLinearEquiv.coe_coe, hsq,
    coeff_inclusion, coeff_helmholtzInv, coeff_derivCLM, coeff_add, coeff_smul, Complex.real_smul]
  ring

/-! ### 3. Lemmas 3.2–3.5 and Lemma 3.1 (`\label{pre}`, `\label{L-core}`, `\label{opA}`) -/

private def pairH1Hm1 (φ : PeriodicSobolev 1) (ψ : PeriodicSobolev (-1)) : ℝ :=
  ⟪besselShiftCLM 1 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ,
    besselShiftCLM 1 (-1) (by norm_num : (0 : ℝ) + (-1) ≤ -1) ψ⟫_ℝ

private lemma pairH1Hm1_inclusion (φ : PeriodicSobolev 1) (z : PeriodicSobolev 0) :
    pairH1Hm1 φ (inclusion (by norm_num : (-1 : ℝ) ≤ 0) z) =
      ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) φ, z⟫_ℝ := by
  rw [pairH1Hm1, inner_eq_tsum, inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  congr 1
  refine congrArg Complex.re ?_
  simp only [coeff_besselShiftCLM, coeff_inclusion]
  rw [star_mul', show star (((besselWeight 1 (-1) k : ℝ) : ℂ)) =
    ((besselWeight 1 (-1) k : ℝ) : ℂ) by simp]
  have hw : ((besselWeight 1 1 k : ℝ) : ℂ) * ((besselWeight 1 (-1) k : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← besselWeight_add, add_neg_cancel, besselWeight_zero_left,
      Complex.ofReal_one]
  linear_combination φ.coeff k * star (z.coeff k) * hw

private lemma eq_zero_of_forall_pairH1Hm1_eq_zero {ψ : PeriodicSobolev (-1)}
    (h : ∀ φ : PeriodicSobolev 1, pairH1Hm1 φ ψ = 0) : ψ = 0 := by
  let φ : PeriodicSobolev 1 := besselShiftCLM 1 (-2) (by norm_num : (1 : ℝ) + (-2) ≤ -1) ψ
  have h1 : besselShiftCLM 1 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ =
      besselShiftCLM 1 (-1) (by norm_num : (0 : ℝ) + (-1) ≤ -1) ψ := by
    simp only [φ, besselShiftCLM_besselShiftCLM]; ext k; simp [show (1 : ℝ) + -2 = -1 by ring]
  have h0 := h φ
  rw [pairH1Hm1, h1, real_inner_self_eq_norm_sq,
    norm_besselShiftCLM_eq 1 (-1) (by ring : (0 : ℝ) + -1 = -1) ψ, sq_eq_zero_iff,
    norm_eq_zero] at h0
  exact h0

private lemma pairH1Hm1_derivCLM_mulActionCLM {s : ℝ} (hs : 3 / 2 < s) (u : PeriodicSobolev s)
    (φ : PeriodicSobolev 1) (z : PeriodicSobolev 0) :
    pairH1Hm1 φ (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
      (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0) (by linarith : (0 : ℝ) ≤ s)
        u z)) =
      -⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ), z⟫_ℝ := by
  let L : PeriodicSobolev 0 →L[ℝ] ℝ :=
    ((innerSL ℝ (besselShiftCLM 1 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ)).comp
      (besselShiftCLM 1 (-1) (by norm_num : (0 : ℝ) + (-1) ≤ -1))).comp
      ((derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)).comp
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u))
  let R : PeriodicSobolev 0 →L[ℝ] ℝ :=
    -(innerSL ℝ (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
      (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ)))
  have hLR_smooth (w : PeriodicSobolev 2) :
      L (inclusion (by norm_num : (0 : ℝ) ≤ 2) w) =
        R (inclusion (by norm_num : (0 : ℝ) ≤ 2) w) := by
    let uw : PeriodicSobolev 1 := mulActionCLM 1 (by linarith : 1 / 2 < s)
      (by linarith : -s ≤ 1) (by linarith : (1 : ℝ) ≤ s) u
      (inclusion (by norm_num : (1 : ℝ) ≤ 2) w)
    have huw_inc : mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
        (by linarith : (0 : ℝ) ≤ s) u (inclusion (by norm_num : (0 : ℝ) ≤ 2) w) =
        inclusion (by norm_num : (0 : ℝ) ≤ 1) uw := by ext k; simp [uw]
    have hduw : derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
        (inclusion (by norm_num : (0 : ℝ) ≤ 1) uw) =
        inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw) := by
      ext k; simp
    change pairH1Hm1 φ
        (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
          (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (inclusion (by norm_num : (0 : ℝ) ≤ 2) w))) =
      -⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ),
        inclusion (by norm_num : (0 : ℝ) ≤ 2) w⟫_ℝ
    rw [huw_inc, hduw, pairH1Hm1_inclusion]
    let φN (N : ℕ) := truncProj 1 1 2 N φ
    have hφN_ten : Tendsto (fun N ↦ inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N))
        atTop (𝓝 φ) := by
      simpa only [show ∀ N, inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N) = truncProj 1 1 1 N φ by
        intro N; ext k; simp [φN]] using tendsto_truncProj 1 1 φ
    have hstep (N : ℕ) :
        ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N)),
          derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw⟫_ℝ =
        -⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N))),
          inclusion (by norm_num : (0 : ℝ) ≤ 2) w⟫_ℝ := by
      let ψ := φN N
      have hibp := derivCLM_mulActionCLM 1 (by norm_num : (3 / 2 : ℝ) < 2)
        (by norm_num : 1 - (2 : ℝ) ≤ 1 - 1) (by norm_num : (1 : ℝ) ≤ 2) ψ uw
      have hibp0 : derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (-2 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) ≤ 2) ψ uw) =
          mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (-1 : ℝ) ≤ 0)
            (by norm_num : (0 : ℝ) ≤ 1) (derivCLM 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) ψ)
            (inclusion (by norm_num : (0 : ℝ) ≤ 1) uw) +
          mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (-2 : ℝ) ≤ 0)
            (by norm_num : (0 : ℝ) ≤ 2) ψ (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw) := by
        ext k
        have hk := congrArg (fun q : PeriodicSobolev (1 - 1) ↦ q.coeff k) hibp
        simpa [coeff_add, coeff_mulActionCLM, coeff_derivCLM, coeff_inclusion] using hk
      have hzero_mean : (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (-2 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) ≤ 2) ψ uw)).coeff 0 = 0 := by
        simp [coeff_derivCLM]
      have h1 : ⟪constEl 1 0 1, derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (-2 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) ≤ 2) ψ uw)⟫_ℝ = 0 := by
        rw [inner_eq_tsum, tsum_eq_single 0 (fun n hn ↦ by simp [coeff_constEl, hn])]
        simp [coeff_constEl, hzero_mean]
      rw [hibp0, inner_add_right] at h1
      have hconst_mul (a : PeriodicSobolev 1) (b : PeriodicSobolev 0) :
          ⟪constEl 1 0 1, mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1)
              (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) a b⟫_ℝ =
            ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) a, b⟫_ℝ := by
        have hLHS : ⟪constEl 1 0 1, mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1)
            (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) a b⟫_ℝ =
            ((mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1)
              (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) a b).coeff 0).re := by
          rw [inner_eq_tsum, tsum_eq_single 0 (fun n hn ↦ by simp [coeff_constEl, hn])]
          simp [coeff_constEl]
        rw [hLHS, coeff_mulActionCLM, inner_eq_tsum]
        have hs_mul := summable_coeff_mul 1 (by norm_num : (-1 : ℝ) ≤ 0)
          (by norm_num : (0 : ℝ) ≤ 1) a b 0
        have hre := Complex.reCLM.map_tsum hs_mul
        simp only [Complex.reCLM_apply] at hre
        rw [hre]
        refine tsum_congr fun k ↦ ?_
        simp only [Real.rpow_zero, one_mul, zero_sub, coeff_inclusion]
        have hneg : a.coeff (-k) * b.coeff k = star (a.coeff k * star (b.coeff k)) := by
          rw [star_mul', star_star, a.coeff_neg k]
        rw [hneg, Complex.star_def, Complex.conj_re]
      have hA : ⟪constEl 1 0 1, mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
          (derivCLM 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) ψ)
          (inclusion (by norm_num : (0 : ℝ) ≤ 1) uw)⟫_ℝ =
          ⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ)),
            inclusion (by norm_num : (0 : ℝ) ≤ 2) w⟫_ℝ := by
        let dψ := derivCLM 1 (by norm_num : (1 : ℝ) + 1 ≤ 2) ψ
        let u₁ := inclusion (by linarith : (1 : ℝ) ≤ s) u
        let w₁ := inclusion (by norm_num : (1 : ℝ) ≤ 2) w
        have heq_uw : uw = mulCLM 1 (by norm_num : (1 / 2 : ℝ) < 1) u₁ w₁ := by
          ext k; simp [uw, u₁, w₁, coeff_mulCLM]
        have heqR : mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ)) =
            inclusion (by norm_num : (0 : ℝ) ≤ 1)
              (mulCLM 1 (by norm_num : (1 / 2 : ℝ) < 1) u₁ dψ) := by
          ext k; simp [dψ, u₁, coeff_mulCLM]
        have hint (a b : PeriodicSobolev 1) :
            ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) a, inclusion (by norm_num : (0 : ℝ) ≤ 1) b⟫_ℝ =
              ∫ x in (0 : ℝ)..1, toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) a x *
                toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) b x := by
          let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
          have hcoe (q : PeriodicSobolev 1) :
              (toRealLpₗᵢ 1 (inclusion (by norm_num : (0 : ℝ) ≤ 1) q) : AddCircle (1 : ℝ) → ℝ)
                =ᵐ[μ] toContinuousMap 1 (by norm_num) q := by
            rw [toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num) q]
            exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) _
          rw [inner_eq_integral_toRealLp, integral_congr_ae (by
              filter_upwards [hcoe a, hcoe b] with x hx₁ hx₂; rw [hx₁, hx₂]),
            AddCircle.integral_haarAddCircle, inv_one, one_smul,
            ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
          simp_rw [toPeriodicFun_def]
        rw [hconst_mul dψ (inclusion (by norm_num : (0 : ℝ) ≤ 1) uw), heq_uw, heqR,
          show inclusion (by norm_num : (0 : ℝ) ≤ 2) w =
            inclusion (by norm_num : (0 : ℝ) ≤ 1) w₁ by ext k; simp [w₁],
          hint, hint]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [toPeriodicFun_mulCLM]; ring
      have hB : ⟪constEl 1 0 1, mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2)
          (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2) ψ
          (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw)⟫_ℝ =
          ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ),
            derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw⟫_ℝ := by
        have hψ_mul : mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 2)
            (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2) ψ
            (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw) =
            mulActionCLM 1 (by norm_num : (1 / 2 : ℝ) < 1)
              (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2) ψ)
              (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw) := by ext k; simp
        rw [hψ_mul, hconst_mul]
      linarith
    have hL_ten : Tendsto (fun N ↦
        ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) (inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N)),
          derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw⟫_ℝ) atTop
        (𝓝 ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) φ,
          derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) uw⟫_ℝ) :=
      (((inclusion (T := 1) (by norm_num : (0 : ℝ) ≤ 1)).continuous.tendsto φ).comp hφN_ten).inner
        tendsto_const_nhds
    have hR_ten : Tendsto (fun N ↦
        -⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (inclusion (by norm_num : (1 : ℝ) ≤ 2) (φN N))),
          inclusion (by norm_num : (0 : ℝ) ≤ 2) w⟫_ℝ) atTop
        (𝓝 (-⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ),
          inclusion (by norm_num : (0 : ℝ) ≤ 2) w⟫_ℝ)) :=
      ((((((mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
        (by linarith : (0 : ℝ) ≤ s) u).continuous.comp
          (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1)).continuous).tendsto φ).comp hφN_ten).inner
            tendsto_const_nhds).neg)
    exact tendsto_nhds_unique hL_ten (hR_ten.congr fun N ↦ (hstep N).symm)
  have hclm : L = R := by
    apply ContinuousLinearMap.ext_on
      ((dense_range_inclusion (T := 1) (by norm_num : (0 : ℝ) ≤ 2)).mono Submodule.subset_span)
    rintro _ ⟨w, rfl⟩
    exact hLR_smooth w
  exact DFunLike.congr_fun hclm z

private lemma inner_du_mul_add_u_deriv_eq_half {s : ℝ} (hs : 3 / 2 < s) (u : PeriodicSobolev s)
    (z w : PeriodicSobolev 0)
    (hw : inclusion (by norm_num : (-1 : ℝ) ≤ 0) w =
      mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1) (by linarith : (-1 : ℝ) ≤ s)
        u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) z)) :
    ⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
        (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) z, z⟫_ℝ +
      ⟪w, z⟫_ℝ =
      -(⟪w, z⟫_ℝ) := by
  let u₁ : PeriodicSobolev ((s - 1) + 1) := inclusion (by linarith : (s - 1) + 1 ≤ s) u
  have hw₁ : inclusion (by linarith : (0 : ℝ) - 1 ≤ 0) w =
      mulActionCLM 1 (by linarith : 1 / 2 < (s - 1) + 1)
        (by linarith : -((s - 1) + 1) ≤ (0 : ℝ) - 1)
        (by linarith : (0 : ℝ) - 1 ≤ (s - 1) + 1) u₁
        (derivCLM 1 (by linarith : ((0 : ℝ) - 1) + 1 ≤ 0) z) := by
    ext k; simpa only [u₁, coeff_inclusion, coeff_mulActionCLM, coeff_derivCLM] using
      congrArg (fun q : PeriodicSobolev (-1) ↦ q.coeff k) hw
  obtain ⟨hz_ten, hw_ten⟩ := friedrichs_core_approx 1 (r := s - 1) (t := 0)
    (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0) (by linarith : (0 : ℝ) ≤ s - 1)
    u₁ z w hw₁
  let zn (n : ℕ) := mollifyGauss 1 0 n 1 z
  let zn_s (n : ℕ) := mollifyGauss 1 0 n (s - 1) z
  have hzn_inc (n : ℕ) : inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n) = mollifyGauss 1 0 n 0 z := by
    ext k; simp [zn]
  have hid_n (n : ℕ) :
      ⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
          (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)
          (inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)),
        inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)⟫_ℝ +
      2 * ⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (zn n)),
        inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)⟫_ℝ = 0 := by
    have hibp_zn := inner_mulActionCLM_derivCLM_eq 1 hs u (zn n)
    rw [inv_one, mul_one] at hibp_zn
    let p₁ : PeriodicSobolev (s - 1) := mulCLM 1 (by linarith : 1 / 2 < s - 1)
      (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) (zn_s n)
    have hp₁ : mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
        (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)
        (inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)) =
        inclusion (by linarith : (0 : ℝ) ≤ s - 1) p₁ := by
      ext k; simp [p₁, zn, zn_s, coeff_mulCLM]
    have hdu_int :
        ⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
            (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)
            (inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)),
          inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)⟫_ℝ =
        ∫ x in (0 : ℝ)..1,
          toPeriodicFun 1 (by linarith : 1 / 2 < s - 1)
            (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) x *
            toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (zn n) x ^ 2 := by
      rw [hp₁]
      let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
      have hcoe1 : (toRealLpₗᵢ 1 (inclusion (by linarith : (0 : ℝ) ≤ s - 1) p₁) :
          AddCircle (1 : ℝ) → ℝ) =ᵐ[μ]
          toContinuousMap 1 (by linarith : 1 / 2 < s - 1) p₁ := by
        rw [toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by linarith : 1 / 2 < s - 1) p₁]
        exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) _
      have hcoe2 : (toRealLpₗᵢ 1 (inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)) :
          AddCircle (1 : ℝ) → ℝ) =ᵐ[μ]
          toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 1) (zn n) := by
        rw [toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap 1 (by norm_num : (1 / 2 : ℝ) < 1) (zn n)]
        exact ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) _
      rw [inner_eq_integral_toRealLp, integral_congr_ae (by
          filter_upwards [hcoe1, hcoe2] with x hx₁ hx₂; rw [hx₁, hx₂]),
        AddCircle.integral_haarAddCircle, inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
      simp_rw [toPeriodicFun_def]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hzn_eq : toPeriodicFun 1 (by linarith : 1 / 2 < s - 1) (zn_s n) x =
          toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1) (zn n) x := by
        dsimp only [zn, zn_s]
        rcases le_total 1 (s - 1) with h1s | hs1
        · rw [← inclusion_mollifyGauss 1 h1s n z, toPeriodicFun_inclusion]
        · rw [← inclusion_mollifyGauss 1 hs1 n z, toPeriodicFun_inclusion]
      simp only [p₁, ← toPeriodicFun_def, toPeriodicFun_mulCLM, hzn_eq]
      ring
    linarith [hibp_zn, hdu_int]
  have hw_eq (n : ℕ) : mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
      (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (zn n)) =
      mulActionCLM 1 (by linarith : 1 / 2 < (s - 1) + 1) (by linarith : -((s - 1) + 1) ≤ 0)
        (by linarith : (0 : ℝ) ≤ (s - 1) + 1) u₁
        (derivCLM 1 (by linarith : (0 : ℝ) + 1 ≤ (0 : ℝ) + 1)
          (mollifyGauss 1 0 n ((0 : ℝ) + 1) z)) := by ext k; simp [u₁, zn]
  have hzn_ten : Tendsto (fun n ↦ inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)) atTop (𝓝 z) :=
    hz_ten.congr fun n ↦ (hzn_inc n).symm
  have hlim : Tendsto (fun n ↦
      ⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
          (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)
          (inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)),
        inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)⟫_ℝ +
      2 * ⟪mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) (zn n)),
        inclusion (by norm_num : (0 : ℝ) ≤ 1) (zn n)⟫_ℝ) atTop
      (𝓝 (⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
          (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) z, z⟫_ℝ +
        2 * ⟪w, z⟫_ℝ)) :=
    ((((mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
      (by linarith : (0 : ℝ) ≤ s - 1)
      (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)).continuous.tendsto z).comp hzn_ten).inner
      hzn_ten).add
      (((hw_ten.congr fun n ↦ (hw_eq n).symm).inner hzn_ten).const_mul 2)
  have hsum0 : ⟪mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
      (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) z, z⟫_ℝ +
      2 * ⟪w, z⟫_ℝ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hid_n n).symm)
  linarith

private lemma derivCLM_mulActionCLM_l2 {s : ℝ} (hs : 3 / 2 < s) (u : PeriodicSobolev s)
    (z : PeriodicSobolev 0) :
    derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u z) =
      inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
            (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) z) +
        mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
          (by linarith : (-1 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) z) := by
  let L : PeriodicSobolev 0 →L[ℝ] PeriodicSobolev (-1) :=
    (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)).comp
      (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
        (by linarith : (0 : ℝ) ≤ s) u)
  let R : PeriodicSobolev 0 →L[ℝ] PeriodicSobolev (-1) :=
    (inclusion (by norm_num : (-1 : ℝ) ≤ 0)).comp
        (mulActionCLM 1 (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ 0)
          (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)) +
      (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
        (by linarith : (-1 : ℝ) ≤ s) u).comp (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0))
  have hLR (N : ℕ) : L (truncProj 1 0 0 N z) = R (truncProj 1 0 0 N z) := by
    let zN := truncProj 1 0 s N z
    have hmul : mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (inclusion (by linarith : (0 : ℝ) ≤ s) zN) =
        inclusion (by linarith : (0 : ℝ) ≤ s) (mulCLM 1 (by linarith : 1 / 2 < s) u zN) := by
      ext k; simp [coeff_mulCLM]
    have hderiv : derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
          (inclusion (by linarith : (0 : ℝ) ≤ s) (mulCLM 1 (by linarith : 1 / 2 < s) u zN)) =
        inclusion (by linarith : (-1 : ℝ) ≤ s - 1) (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s)
          (mulCLM 1 (by linarith : 1 / 2 < s) u zN)) := by
      ext k; simp
    change derivCLM 1 _ (mulActionCLM 1 _ _ _ u (truncProj 1 0 0 N z)) = _
    rw [show truncProj 1 0 0 N z = inclusion (by linarith : (0 : ℝ) ≤ s) zN by
        ext k; simp [zN],
      hmul, hderiv, derivCLM_mulCLM 1 hs u zN, map_add]
    ext k
    simp only [R, zN, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      coeff_add, coeff_inclusion, coeff_mulCLM, coeff_mulActionCLM, coeff_derivCLM,
      coeff_truncProj]
  exact tendsto_nhds_unique ((L.continuous.tendsto z).comp (tendsto_truncProj 1 0 z))
    (((R.continuous.tendsto z).comp (tendsto_truncProj 1 0 z)).congr fun N ↦ (hLR N).symm)

/-- Quasi-`$m$`-accretivity and `C₀`-semigroup generation in `L²(𝕊)` for `c u ∂_x` (`c : ℝ`,
`u ∈ H^s(𝕊)`, `s > 3 / 2`). -/
theorem l2_transportPMap_quasiMAccretive (s : ℝ) (hs : 3 / 2 < s) (c : ℝ) (u : PeriodicSobolev s) :
    let G := transportPMap s 0 hs (by linarith) (by linarith) c u
    let β := |c| * (1 / 2) *
      ‖toContinuousMap 1 (by linarith : 1 / 2 < s - 1)
        (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)‖
    G.IsClosed ∧ Dense (G.domain : Set (PeriodicSobolev 0)) ∧ 0 ≤ β ∧
      (∀ w : G.domain, -β * ‖(w : PeriodicSobolev 0)‖ ^ 2 ≤ ⟪G w, (w : PeriodicSobolev 0)⟫_ℝ) ∧
      (∀ lam : ℝ, β < lam →
        Function.Surjective (fun w : G.domain ↦ G w + lam • (w : PeriodicSobolev 0))) ∧
      (∃ T_u : StronglyContinuousSemigroup (PeriodicSobolev 0),
        T_u.generator = -G ∧ ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (β * (t : ℝ))) := by
  intro G β
  have hclosed : G.IsClosed := isClosed_transportPMap s 0 hs _ _ c u
  have hdense : Dense (G.domain : Set (PeriodicSobolev 0)) :=
    dense_domain_transportPMap s 0 hs (by linarith) (by linarith) c u
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  have hacc : ∀ w : G.domain,
      -β * ‖(w : PeriodicSobolev 0)‖ ^ 2 ≤ ⟪G w, (w : PeriodicSobolev 0)⟫_ℝ := by
    intro w
    by_cases hc : c = 0
    · have hGw0 : G w = 0 := (transportPMap_apply_eq_iff s 0 hs _ _ c u w 0).mpr (by simp [hc])
      rw [hGw0, inner_zero_left]
      have : 0 ≤ β * ‖(w : PeriodicSobolev 0)‖ ^ 2 := by positivity
      linarith
    · let w₁ := c⁻¹ • G w
      have hw₁ : inclusion (by norm_num : (-1 : ℝ) ≤ 0) w₁ =
          mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
            (by linarith : (-1 : ℝ) ≤ s) u
            (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) (w : PeriodicSobolev 0)) := by
        have hGw_spec := inclusion_transportPMap_apply s 0 hs (by linarith) (by linarith) c u w
        ext k
        have hk := congrArg (fun q : PeriodicSobolev (0 - 1) ↦ q.coeff k)
          (congrArg (fun q ↦ c⁻¹ • q) hGw_spec)
        simpa [w₁, G, coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM,
          smul_smul, inv_mul_cancel₀ hc] using hk
      have hibp := abs_inner_mulActionCLM_derivCLM_le 1 hs u (w : PeriodicSobolev 0) w₁ hw₁
      have hGw : G w = c • w₁ := by simp [w₁, smul_smul, mul_inv_cancel₀ hc]
      rw [hGw, real_inner_smul_left]
      have habs : |c * ⟪w₁, (w : PeriodicSobolev 0)⟫_ℝ| ≤ β * ‖(w : PeriodicSobolev 0)‖ ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hibp (abs_nonneg c)).trans_eq (by dsimp [β]; ring)
      linarith [(abs_le.mp habs).1]
  have hsurj : ∀ lam : ℝ, β < lam →
      Function.Surjective (fun w : G.domain ↦ G w + lam • (w : PeriodicSobolev 0)) := by
    intro lam hlam
    refine surjective_add_smul_of_isClosed_of_denseRange hclosed hacc hlam ?_
    let L : G.domain →ₗ[ℝ] PeriodicSobolev 0 := G.toFun + lam • G.domain.subtype
    change Dense (LinearMap.range L : Set (PeriodicSobolev 0))
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro z hz
    have horth (φ : PeriodicSobolev 1) :
        ⟪c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
            (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ) +
          lam • inclusion (by norm_num : (0 : ℝ) ≤ 1) φ, z⟫_ℝ = 0 := by
      have hmem : inclusion (by norm_num : (0 : ℝ) ≤ 1) φ ∈ G.domain := by
        refine ⟨c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ), ?_⟩
        ext k; simp
      let wφ : G.domain := ⟨inclusion (by norm_num : (0 : ℝ) ≤ 1) φ, hmem⟩
      have hGwφ : G wφ = c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (0 : ℝ) + 1 ≤ 1) φ) := by
        apply (transportPMap_apply_eq_iff s 0 hs _ _ c u wφ _).mpr
        ext k; simp [wφ]
      have hzL := (Submodule.mem_orthogonal (LinearMap.range L) z).mp hz
        (L wφ) ⟨wφ, rfl⟩
      dsimp only [L] at hzL
      rw [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_subtype] at hzL
      change ⟪G wφ + lam • inclusion (by norm_num : (0 : ℝ) ≤ 1) φ, z⟫_ℝ = 0 at hzL
      rwa [hGwφ] at hzL
    have hp_zero : ∀ φ : PeriodicSobolev 1,
        pairH1Hm1 φ (c • derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
            (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
              (by linarith : (0 : ℝ) ≤ s) u z) -
          inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lam • z)) = 0 := by
      intro φ
      simp only [pairH1Hm1, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
      have h1 := pairH1Hm1_derivCLM_mulActionCLM hs u φ z
      have h2 := pairH1Hm1_inclusion φ (lam • z)
      simp only [pairH1Hm1] at h1 h2
      rw [map_smul] at h2
      have ho := horth φ
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at ho
      rw [h1, show ⟪besselShiftCLM 1 1 _ φ, besselShiftCLM 1 (-1) _ (inclusion _ z)⟫_ℝ =
        ⟪inclusion (by norm_num : (0 : ℝ) ≤ 1) φ, z⟫_ℝ from pairH1Hm1_inclusion φ z]
      linarith
    have heq_hm1 : c • derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0)
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ 0)
          (by linarith : (0 : ℝ) ≤ s) u z) =
        inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lam • z) :=
      sub_eq_zero.mp (eq_zero_of_forall_pairH1Hm1_eq_zero hp_zero)
    let du_z : PeriodicSobolev 0 := mulActionCLM 1 (by linarith : 1 / 2 < s - 1)
      (by linarith : -(s - 1) ≤ 0) (by linarith : (0 : ℝ) ≤ s - 1)
      (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u) z
    rw [derivCLM_mulActionCLM_l2 hs u z, smul_add] at heq_hm1
    by_cases hc : c = 0
    · simp only [hc, zero_smul, zero_add] at heq_hm1
      have hlamz : lam • z = 0 := inclusion_injective (by norm_num : (-1 : ℝ) ≤ 0)
        (heq_hm1.symm.trans (map_zero _).symm)
      exact (smul_eq_zero.mp hlamz).resolve_left (by linarith)
    · let w₀ : PeriodicSobolev 0 := c⁻¹ • (lam • z - c • du_z)
      have hw₀ : inclusion (by norm_num : (-1 : ℝ) ≤ 0) w₀ =
          mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
            (by linarith : (-1 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) z) := by
        have hsub : inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lam • z - c • du_z) =
            c • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
              (by linarith : (-1 : ℝ) ≤ s) u
              (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) z) := by
          rw [map_sub, ← heq_hm1, map_smul]; abel
        simp only [w₀, map_smul, hsub, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hhalf := inner_du_mul_add_u_deriv_eq_half hs u z w₀ hw₀
      have hibp := abs_inner_mulActionCLM_derivCLM_le 1 hs u z w₀ hw₀
      have hlam_inner : lam * ‖z‖ ^ 2 = -c * ⟪w₀, z⟫_ℝ := by
        have hcw₀ : c * ⟪du_z, z⟫_ℝ + c * ⟪w₀, z⟫_ℝ = lam * ‖z‖ ^ 2 := by
          have hvec : c • du_z + c • w₀ = lam • z := by simp [w₀, smul_smul, mul_inv_cancel₀ hc]
          have hi := congrArg (fun q : PeriodicSobolev 0 ↦ ⟪q, z⟫_ℝ) hvec
          rw [inner_add_left, real_inner_smul_left (x := du_z), real_inner_smul_left (x := w₀),
            real_inner_smul_left (x := z), real_inner_self_eq_norm_sq] at hi
          exact hi
        change ⟪du_z, z⟫_ℝ + ⟪w₀, z⟫_ℝ = -⟪w₀, z⟫_ℝ at hhalf
        linear_combination -hcw₀ + c * hhalf
      have habs : |-c * ⟪w₀, z⟫_ℝ| ≤ β * ‖z‖ ^ 2 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left hibp (abs_nonneg c)).trans_eq (by dsimp [β]; ring)
      have hle : lam * ‖z‖ ^ 2 ≤ β * ‖z‖ ^ 2 := by linarith [(abs_le.mp habs).2]
      have hsq0 : ‖z‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  obtain ⟨T_u, hgen, hbound⟩ := exists_semigroup_neg_of_quasiMAccretive hdense hacc
    ⟨β + 1, by linarith, hsurj (β + 1) (by linarith)⟩
  exact ⟨hclosed, hdense, hβ_nn, hacc, hsurj, T_u, hgen, hbound⟩

/-- **Lemma 3.2 (`\label{pre}`, `main.tex:551-553`).** For `s > 3 / 2` and `u ∈ H^s(𝕊)`, the
transport operator `u ∂_x` in `L²(𝕊)` (`l2UnitTransport s hs u`) is closed, densely defined, and
quasi-`$m$`-accretive. -/
theorem lemma3_2_pre (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    (l2UnitTransport s hs u).IsClosed ∧
      Dense ((l2UnitTransport s hs u).domain : Set (PeriodicSobolev 0)) ∧
      ∃ β ≥ 0,
        (∀ w : (l2UnitTransport s hs u).domain,
          -β * ‖(w : PeriodicSobolev 0)‖ ^ 2 ≤ ⟪l2UnitTransport s hs u w, (w : _)⟫_ℝ) ∧
        (∀ lam : ℝ, β < lam →
          Function.Surjective
            (fun w : (l2UnitTransport s hs u).domain ↦ l2UnitTransport s hs u w + lam • (w : _))) ∧
        (∃ T_u : StronglyContinuousSemigroup (PeriodicSobolev 0),
          T_u.generator = -(l2UnitTransport s hs u) ∧
            ∀ t : ℝ≥0, ‖T_u t‖ ≤ Real.exp (β * (t : ℝ))) := by
  obtain ⟨hcl, hd, hβ, hacc, hsurj, hsg⟩ := l2_transportPMap_quasiMAccretive s hs 1 u
  exact ⟨hcl, hd, _, hβ, hacc, hsurj, hsg⟩

/-- **Lemma 3.3 (`\label{L-core}`, `main.tex:609-612`).** For `s > 3 / 2`, `u ∈ H^s(𝕊)`, and
`v ∈ D(A(u))`, there exist `1`-periodic `C^∞` functions `f_n : ℝ → ℝ` whose `H^{s-1}(𝕊)` classes
`v_n` belong to `D(A(u))` and satisfy `v_n → v` and `A(u) v_n → A(u) v` strongly in `H^{s-1}(𝕊)`. -/
theorem lemma3_3_core (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s)
    (v : (novikovOpA s hs u).domain) :
    ∃ (f : ℕ → ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n) ∧ Function.Periodic (f n) 1)
      (hv_mem : ∀ n : ℕ, ofSmoothPeriodic 1 (s - 1) (hf n).2 (hf n).1 ∈
        (novikovOpA s hs u).domain),
      Tendsto (fun n ↦ ofSmoothPeriodic 1 (s - 1) (hf n).2 (hf n).1)
        atTop (𝓝 (v : PeriodicSobolev (s - 1))) ∧
      Tendsto (fun n ↦ novikovOpA s hs u ⟨_, hv_mem n⟩) atTop (𝓝 (novikovOpA s hs u v)) := by
  let f : ℕ → ℝ → ℝ := fun n ↦
    toPeriodicFun 1 (by norm_num : (1 / 2 : ℝ) < 1)
      (mollifyGauss 1 (s - 1) n 1 (v : PeriodicSobolev (s - 1)))
  have hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n) ∧ Function.Periodic (f n) 1 := by
    intro n
    refine ⟨contDiff_infty.2 fun k ↦ ?_, periodic_toPeriodicFun 1 _ _⟩
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := k.cast_nonneg
    have heq : f n = toPeriodicFun 1 (by linarith : 1 / 2 < (k : ℝ) + 1)
        (mollifyGauss 1 (s - 1) n ((k : ℝ) + 1) (v : PeriodicSobolev (s - 1))) := by
      dsimp [f]
      rw [← inclusion_mollifyGauss 1 (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) n
        (v : PeriodicSobolev (s - 1)), toPeriodicFun_inclusion]
    rw [heq]
    exact contDiff_toPeriodicFun 1 (by linarith : (k : ℝ) + 1 / 2 < (k : ℝ) + 1) _
  have hof_eq (n : ℕ) :
      ofSmoothPeriodic 1 (s - 1) (hf n).2 (hf n).1 =
        mollifyGauss 1 (s - 1) n (s - 1) (v : PeriodicSobolev (s - 1)) := by
    apply toContinuousMap_injective 1 (by linarith : 1 / 2 < s - 1)
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← toPeriodicFun_def, toPeriodicFun_ofSmoothPeriodic 1 (by linarith : 1 / 2 < s - 1)]
    dsimp [f]
    rw [← toPeriodicFun_def]
    rcases le_total 1 (s - 1) with h1s | hs1
    · rw [← inclusion_mollifyGauss 1 h1s n (v : PeriodicSobolev (s - 1)),
        toPeriodicFun_inclusion]
    · rw [← inclusion_mollifyGauss 1 hs1 n (v : PeriodicSobolev (s - 1)),
        toPeriodicFun_inclusion]
  have hv_mem (n : ℕ) :
      ofSmoothPeriodic 1 (s - 1) (hf n).2 (hf n).1 ∈ (novikovOpA s hs u).domain := by
    rw [hof_eq n, ← inclusion_mollifyGauss 1 (by linarith : s - 1 ≤ (s - 1) + 1) n]
    exact inclusion_mem_transportPMap_domain s (s - 1) hs (by linarith) (by linarith) (-2) u
      (mollifyGauss 1 (s - 1) n ((s - 1) + 1) (v : PeriodicSobolev (s - 1)))
  refine ⟨f, hf, hv_mem, ?_, ?_⟩
  · simpa only [hof_eq] using tendsto_mollifyGauss 1 (s - 1) (v : PeriodicSobolev (s - 1))
  · let u₁ : PeriodicSobolev ((s - 1) + 1) := inclusion (by linarith : (s - 1) + 1 ≤ s) u
    let w₀ : PeriodicSobolev (s - 1) := (-2⁻¹ : ℝ) • novikovOpA s hs u v
    have hw₀ : inclusion (by linarith : (s - 1) - 1 ≤ s - 1) w₀ =
        mulActionCLM 1 (by linarith : 1 / 2 < (s - 1) + 1)
          (by linarith : -((s - 1) + 1) ≤ (s - 1) - 1)
          (by linarith : (s - 1) - 1 ≤ (s - 1) + 1) u₁
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (v : _)) := by
      have hv_spec := inclusion_transportPMap_apply s (s - 1) hs (by linarith) (by linarith)
        (-2) u v
      simp only [w₀, map_smul, novikovOpA, hv_spec, smul_smul]
      norm_num
      ext k; simp [u₁]
    obtain ⟨_, hw_ten⟩ := friedrichs_core_approx 1 (r := s - 1) (t := s - 1)
      (by linarith : 1 / 2 < s - 1) (by linarith : -(s - 1) ≤ s - 1) le_rfl
      u₁ (v : PeriodicSobolev (s - 1)) w₀ hw₀
    have hsmul := hw_ten.const_smul (-2 : ℝ)
    have hlim_eq : (-2 : ℝ) • w₀ = novikovOpA s hs u v := by simp [w₀, smul_smul]
    rw [hlim_eq] at hsmul
    refine hsmul.congr fun n ↦ ?_
    symm
    apply (transportPMap_apply_eq_iff s (s - 1) hs _ _ (-2) u ⟨_, hv_mem n⟩ _).mpr
    ext k
    simp [hof_eq n, u₁, coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM,
      coeff_mollifyGauss]

/-- **Lemma 3.4 (`\label{adm}`, `main.tex:664-666`, Pazy's admissibility lemma).** Let `Y` be
continuously embedded in `X` via `ι` and isomorphic to `X` via `Q : Y ≃L[ℝ] X`. For any
`C₀`-semigroup `T` on `X`, `(Y, ι)` is `T`-admissible iff `Q (T.generator)_Y Q⁻¹` generates a
`C₀`-semigroup on `X`, in which case the generator of the restricted semigroup on `Y` is the part of
`T.generator` in `Y`. -/
theorem lemma3_4_adm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : StronglyContinuousSemigroup X) {ι : Y →L[ℝ] X} (hι : Function.Injective ι)
    (Q : Y ≃L[ℝ] X) :
    (IsAdmissibleSubspace T ι ↔
      ∃ T₁ : StronglyContinuousSemigroup X,
        T₁.generator = conjByEquiv Q (partInSubspace T.generator ι hι)) ∧
    (∀ hadm : IsAdmissibleSubspace T ι,
      (admissibleSemigroup hadm).generator = partInSubspace T.generator ι hι) :=
  ⟨isAdmissibleSubspace_iff_exists_generator_eq_conjByEquiv T hι Q,
    fun hadm ↦ admissibleSemigroup_generator hadm hι⟩

/-- **Lemma 3.5 (`\label{L-comm}`, `main.tex:669-676`, Taylor's commutator estimate).** For `m > 0`,
`s ≥ 0`, and `3 / 2 < s + m ≤ σ`, `[Λ^m, f] g ∈ H^s(𝕊)` satisfies
`‖[Λ^m, f] g‖_s ≤ C ‖f‖_σ ‖g‖_{s+m-1}`. -/
theorem lemma3_5_taylor_comm {m s σ : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (hsm : 3 / 2 < s + m)
    (hσ : s + m ≤ σ) :
    ∃ C > 0, ∀ (f : PeriodicSobolev σ) (g : PeriodicSobolev (s + m - 1)),
      ∃ w : PeriodicSobolev s,
        inclusion hs w = besselCommutatorCLM 1 (by linarith : 1 / 2 < s + m - 1)
          (by linarith : -1 / 2 < m) (by linarith : m ≤ (s + m - 1) + 1)
          (inclusion (by linarith : (s + m - 1) + 1 ≤ σ) f)
          (inclusion (by linarith : m - 1 ≤ s + m - 1) g) ∧
        ‖w‖ ≤ C * ‖f‖ * ‖g‖ :=
  exists_pos_norm_besselCommutator_taylor_le 1 hm hs hsm hσ

private def isoSm1ToL2 (s : ℝ) : PeriodicSobolev (s - 1) ≃ₗᵢ[ℝ] PeriodicSobolev 0 where
  toFun := besselShiftCLM 1 (s - 1) (by linarith : (0 : ℝ) + (s - 1) ≤ s - 1)
  map_add' u v := map_add _ u v
  map_smul' c u := map_smul _ c u
  invFun := besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0)
  left_inv u := by rw [besselShiftCLM_besselShiftCLM]; ext k; simp
  right_inv v := by rw [besselShiftCLM_besselShiftCLM]; ext k; simp
  norm_map' u := norm_besselShiftCLM_eq 1 (s - 1) (by ring : (0 : ℝ) + (s - 1) = s - 1) u

private lemma coeff_isoSm1ToL2_apply (s : ℝ) (y : PeriodicSobolev (s - 1)) (k : ℤ) :
    (isoSm1ToL2 s y).coeff k =
      ((besselWeight 1 (s - 1) k : ℝ) : ℂ) * y.coeff k := by
  simp [isoSm1ToL2, coeff_besselShiftCLM]

private lemma coeff_isoSm1ToL2_symm (s : ℝ) (x : PeriodicSobolev 0) (k : ℤ) :
    ((isoSm1ToL2 s).symm x).coeff k =
      ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) * x.coeff k := by
  change (besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0) x).coeff k = _
  simp [coeff_besselShiftCLM]

private def commB1L2 (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    PeriodicSobolev 0 →L[ℝ] PeriodicSobolev 0 :=
  (-2 : ℝ) • ((besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith)
    (by linarith) (inclusion (by linarith : (s - 1) + 1 ≤ s) u)).comp
    ((derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)).comp
      (besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0))))

private lemma partInSubspace_l2Novikov_eq_novikovOpA (s : ℝ) (hs : 3 / 2 < s)
    (u : PeriodicSobolev s) :
    partInSubspace (transportPMap s 0 hs (by linarith) (by linarith) (-2) u)
      (inclusion (by linarith : (0 : ℝ) ≤ s - 1))
      (inclusion_injective (by linarith : (0 : ℝ) ≤ s - 1)) = novikovOpA s hs u := by
  let ι₀ := inclusion (T := 1) (by linarith : (0 : ℝ) ≤ s - 1)
  have hι₀ := inclusion_injective (T := 1) (by linarith : (0 : ℝ) ≤ s - 1)
  let G₀ := transportPMap s 0 hs (by linarith) (by linarith) (-2) u
  refine LinearPMap.ext ?_ fun y hy₁ hy₂ ↦ ?_
  · ext y
    simp only [mem_partInSubspace_domain_iff, mem_transportPMap_domain_iff]
    constructor
    · rintro ⟨⟨w₀, hw₀⟩, z, hz⟩
      refine ⟨z, ?_⟩
      have hG₀ : G₀ ⟨ι₀ y, ⟨w₀, hw₀⟩⟩ = w₀ :=
        (transportPMap_apply_eq_iff s 0 hs _ _ (-2) u ⟨ι₀ y, ⟨w₀, hw₀⟩⟩ w₀).mpr hw₀
      rw [hG₀] at hz
      have hcoeff : ∀ k : ℤ, z.coeff k = ((-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s)
          (by linarith : -s ≤ (s - 1) - 1) (by linarith : (s - 1) - 1 ≤ s) u
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) y)).coeff k := by
        intro k
        have hk := congrArg (fun q : PeriodicSobolev (0 - 1) ↦ q.coeff k) hw₀
        have hzk := congrArg (fun q : PeriodicSobolev 0 ↦ q.coeff k) hz
        simp only [coeff_inclusion, coeff_smul, coeff_mulActionCLM,
          coeff_derivCLM] at hk hzk ⊢
        exact hzk.trans hk
      ext k; simpa only [coeff_inclusion] using hcoeff k
    · rintro ⟨z, hz⟩
      have hw₀ : inclusion (by linarith : (0 : ℝ) - 1 ≤ 0) (ι₀ z) =
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (0 : ℝ) - 1)
            (by linarith : (0 : ℝ) - 1 ≤ s) u
            (derivCLM 1 (by linarith : ((0 : ℝ) - 1) + 1 ≤ 0) (ι₀ y)) := by
        ext k
        have hzk := congrArg (fun q : PeriodicSobolev ((s - 1) - 1) ↦ q.coeff k) hz
        simpa [ι₀, coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM] using hzk
      refine ⟨⟨ι₀ z, hw₀⟩, z, ?_⟩
      symm
      exact (transportPMap_apply_eq_iff s 0 hs _ _ (-2) u ⟨ι₀ y, ⟨ι₀ z, hw₀⟩⟩ (ι₀ z)).mpr hw₀
  · apply (partInSubspace_apply_eq_iff G₀ ι₀ hι₀ ⟨(y : _), hy₁⟩ _).mpr
    symm
    apply (transportPMap_apply_eq_iff s 0 hs _ _ (-2) u ⟨ι₀ (y : _), hy₁.choose⟩ _).mpr
    have hy_spec := inclusion_transportPMap_apply s (s - 1) hs (by linarith) (by linarith) (-2) u
      ⟨(y : _), hy₂⟩
    ext k
    have hk := congrArg (fun q : PeriodicSobolev ((s - 1) - 1) ↦ q.coeff k) hy_spec
    simpa [ι₀, coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM] using hk

private lemma conjByEquiv_novikovOpA_eq_vadd (s : ℝ) (hs : 3 / 2 < s) (u : PeriodicSobolev s) :
    conjByEquiv (isoSm1ToL2 s).toContinuousLinearEquiv (novikovOpA s hs u) =
      (commB1L2 s hs u : PeriodicSobolev 0 →ₗ[ℝ] PeriodicSobolev 0) +ᵥ
        transportPMap s 0 hs (by linarith) (by linarith) (-2) u := by
  let Q := (isoSm1ToL2 s).toContinuousLinearEquiv
  let u₁ : PeriodicSobolev ((s - 1) + 1) := inclusion (by linarith : (s - 1) + 1 ≤ s) u
  have hrel (x : PeriodicSobolev 0) :
      besselShiftCLM 1 (s - 1) (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)
          ((-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s)
            (by linarith : -s ≤ (s - 1) - 1) (by linarith : (s - 1) - 1 ≤ s) u
            (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))) =
        inclusion (by norm_num : (-1 : ℝ) ≤ 0) (commB1L2 s hs u x) +
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s)
            (by linarith : -s ≤ (-1 : ℝ)) (by linarith : (-1 : ℝ) ≤ s) u
            (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x) := by
    have hcomm := inclusion_besselCommutatorCLM_eq 1 (r := s - 1) (t := s - 1) (by linarith)
      (by linarith) (by linarith) u₁
      (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))
    have hsmul := congrArg (fun q : PeriodicSobolev (-1) ↦ (-2 : ℝ) • q) hcomm
    have hshift_deriv :
        besselShiftCLM 1 (s - 1) (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x)) =
        derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x := by
      ext k
      have hQsymm : (Q.symm x).coeff k = ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) * x.coeff k := by
        simpa [Q] using coeff_isoSm1ToL2_symm s x k
      simp only [coeff_besselShiftCLM, coeff_derivCLM, hQsymm, Complex.ofReal_one, div_one]
      have hw : ((besselWeight 1 (s - 1) k : ℝ) : ℂ) *
          ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← besselWeight_add, add_neg_cancel, besselWeight_zero_left,
          Complex.ofReal_one]
      linear_combination (2 * π * Complex.I * k : ℂ) * x.coeff k * hw
    ext k
    have hk := congrArg (fun q : PeriodicSobolev (-1) ↦ q.coeff k) hsmul
    have hdk_eq :
        (besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith) (by linarith)
          u₁ (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))).coeff k =
        (besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith) (by linarith)
          u₁ (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
            (besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0) x))).coeff k := by
      congr 2
    have hmul_lhs :
        (mulActionCLM 1 (by linarith : 1 / 2 < (s - 1) + 1)
          (by linarith : -((s - 1) + 1) ≤ (s - 1) - 1)
          (by linarith : (s - 1) - 1 ≤ (s - 1) + 1) u₁
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))).coeff k =
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (s - 1) - 1)
          (by linarith : (s - 1) - 1 ≤ s) u
          (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))).coeff k := by
      simp only [u₁, coeff_mulActionCLM, coeff_inclusion]
    have hmul_rhs :
        (mulActionCLM 1 (by linarith : 1 / 2 < (s - 1) + 1) (by linarith : -((s - 1) + 1) ≤ -1)
          (by linarith : (-1 : ℝ) ≤ (s - 1) + 1) u₁
          (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x)).coeff k =
        (mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ -1)
          (by linarith : (-1 : ℝ) ≤ s) u
          (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x)).coeff k := by
      simp only [u₁, coeff_mulActionCLM, coeff_inclusion]
    simp only [commB1L2, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      smul_sub, coeff_add, coeff_sub, coeff_smul, coeff_inclusion, coeff_besselShiftCLM,
      hshift_deriv, hdk_eq, hmul_lhs, hmul_rhs, Complex.real_smul] at hk ⊢
    linear_combination -hk
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    simp only [mem_conjByEquiv_domain_iff, LinearPMap.vadd_domain, mem_transportPMap_domain_iff]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨Q z - commB1L2 s hs u x, ?_⟩
      have hQz : besselShiftCLM 1 (s - 1) (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)
          (inclusion (by linarith : (s - 1) - 1 ≤ s - 1) z) =
          inclusion (by norm_num : (-1 : ℝ) ≤ 0) (Q z) := by
        ext k; simp [Q, coeff_isoSm1ToL2_apply]
      have h1 := congrArg (besselShiftCLM 1 (s - 1)
        (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)) hz
      rw [hQz, hrel x] at h1
      have hsub_hm1 : inclusion (by norm_num : (-1 : ℝ) ≤ 0) (Q z - commB1L2 s hs u x) =
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (-1 : ℝ))
            (by linarith : (-1 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x) := by
        rw [map_sub, sub_eq_iff_eq_add', h1]
      ext k
      have hk := congrArg (fun q : PeriodicSobolev (-1) ↦ q.coeff k) hsub_hm1
      simpa [coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM] using hk
    · rintro ⟨w₀, hw₀⟩
      refine ⟨Q.symm (w₀ + commB1L2 s hs u x), ?_⟩
      have hw₀' : inclusion (by norm_num : (-1 : ℝ) ≤ 0) w₀ =
          (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (-1 : ℝ))
            (by linarith : (-1 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) x) := by
        ext k
        have hk := congrArg (fun q : PeriodicSobolev (0 - 1) ↦ q.coeff k) hw₀
        simpa [coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM] using hk
      have h1 : besselShiftCLE 1 (s - 1) (by ring : (-1 : ℝ) + (s - 1) = (s - 1) - 1)
          (inclusion (by linarith : (s - 1) - 1 ≤ s - 1) (Q.symm (w₀ + commB1L2 s hs u x))) =
          besselShiftCLE 1 (s - 1) (by ring : (-1 : ℝ) + (s - 1) = (s - 1) - 1)
            ((-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s)
              (by linarith : -s ≤ (s - 1) - 1) (by linarith : (s - 1) - 1 ≤ s) u
              (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1) (Q.symm x))) := by
        rw [besselShiftCLE_apply, besselShiftCLE_apply, hrel x, ← hw₀', ← map_add, add_comm w₀]
        ext k
        have hQsymm : (Q.symm (commB1L2 s hs u x + w₀)).coeff k =
            ((besselWeight 1 (-(s - 1)) k : ℝ) : ℂ) * (commB1L2 s hs u x + w₀).coeff k := by
          simpa [Q] using coeff_isoSm1ToL2_symm s (commB1L2 s hs u x + w₀) k
        simp only [coeff_besselShiftCLM, coeff_inclusion, hQsymm]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← besselWeight_add, add_neg_cancel,
          besselWeight_zero_left, Complex.ofReal_one, one_mul]
      exact (besselShiftCLE 1 (s - 1)
        (by ring : (-1 : ℝ) + (s - 1) = (s - 1) - 1)).injective h1
  · rw [conjByEquiv_apply, LinearPMap.vadd_apply]
    have hz := inclusion_transportPMap_apply s (s - 1) hs (by linarith) (by linarith) (-2) u
      ⟨Q.symm (x : _), hx₁⟩
    have hw := inclusion_transportPMap_apply s 0 hs (by linarith) (by linarith) (-2) u
      ⟨(x : _), hx₂⟩
    have hw' : inclusion (by norm_num : (-1 : ℝ) ≤ 0)
        (transportPMap s 0 hs (by linarith) (by linarith) (-2) u ⟨(x : _), hx₂⟩) =
        (-2 : ℝ) • mulActionCLM 1 (by linarith : 1 / 2 < s) (by linarith : -s ≤ (-1 : ℝ))
          (by linarith : (-1 : ℝ) ≤ s) u (derivCLM 1 (by norm_num : (-1 : ℝ) + 1 ≤ 0) (x : _)) := by
      ext k
      have hk := congrArg (fun q : PeriodicSobolev (0 - 1) ↦ q.coeff k) hw
      simpa [coeff_inclusion, coeff_smul, coeff_mulActionCLM, coeff_derivCLM] using hk
    apply inclusion_injective (by norm_num : (-1 : ℝ) ≤ 0)
    have h1 := congrArg (besselShiftCLM 1 (s - 1)
      (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)) hz
    have hQz : besselShiftCLM 1 (s - 1) (by linarith : (-1 : ℝ) + (s - 1) ≤ (s - 1) - 1)
        (inclusion (by linarith : (s - 1) - 1 ≤ s - 1)
          (novikovOpA s hs u ⟨Q.symm (x : _), hx₁⟩)) =
        inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (Q (novikovOpA s hs u ⟨Q.symm (x : _), hx₁⟩)) := by
      ext k; simp [Q, coeff_isoSm1ToL2_apply]
    rw [hQz, hrel (x : _), ← hw'] at h1
    simpa only [map_add, ContinuousLinearMap.coe_coe] using h1

/-- **Lemma 3.1 (`\label{opA}`, `main.tex:541-547`, Kato hypothesis `(A1)`).** For every
`s > 3 / 2`, `novikovOpA s hs` (`A(u) = -2 u ∂_x` in `H^{s-1}(𝕊)`) satisfies
`IsQuasiMAccretiveOnBalls`: on every ball `‖u‖_s ≤ r`, `-A(u)` generates a `C₀`-semigroup `T_u`
on `H^{s-1}(𝕊)` with `‖T_u(t)‖ ≤ exp(ω_r t)` for a uniform constant `ω_r ≥ 0`. -/
theorem lemma3_1_opA (s : ℝ) (hs : 3 / 2 < s) :
    IsQuasiMAccretiveOnBalls (novikovOpA s hs) := by
  intro r hr
  let L_inf := toContinuousMap 1 (by linarith : 1 / 2 < s - 1)
  let L_comm := besselCommutatorCLM 1 (r := s - 1) (t := s - 1) (by linarith) (by linarith)
    (by linarith)
  let ω_r : ℝ := (‖L_inf‖ + 2 * ‖L_comm‖) * r
  refine ⟨ω_r, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨_, _, _, _, _, T₀, hT₀_gen, hT₀_bd⟩ := l2_transportPMap_quasiMAccretive s hs (-2) u
  let ι₀ := inclusion (T := 1) (by linarith : (0 : ℝ) ≤ s - 1)
  have hι₀ := inclusion_injective (T := 1) (by linarith : (0 : ℝ) ≤ s - 1)
  let Q := isoSm1ToL2 s
  have hpart := partInSubspace_l2Novikov_eq_novikovOpA s hs u
  have hconj_neg :
      conjByEquiv Q.toContinuousLinearEquiv (partInSubspace T₀.generator ι₀ hι₀) =
        ((-commB1L2 s hs u : PeriodicSobolev 0 →L[ℝ] PeriodicSobolev 0) :
          PeriodicSobolev 0 →ₗ[ℝ] PeriodicSobolev 0) +ᵥ T₀.generator := by
    rw [hT₀_gen, partInSubspace_neg, hpart, conjByEquiv_neg, conjByEquiv_novikovOpA_eq_vadd]
    refine LinearPMap.ext (by ext x; simp) fun x _ _ ↦ ?_
    simp only [LinearPMap.neg_apply, LinearPMap.vadd_apply, ContinuousLinearMap.toLinearMap_neg,
      LinearMap.neg_apply]
    abel
  obtain ⟨hadm, hnorm_adm⟩ := norm_admissibleSemigroup_le_of_isometry T₀ hT₀_bd hι₀ Q hconj_neg
  refine ⟨admissibleSemigroup hadm, ?_, fun t ↦ (hnorm_adm t).trans ?_⟩
  · rw [admissibleSemigroup_generator hadm hι₀, hT₀_gen, partInSubspace_neg, hpart]
  · apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_right ?_ t.coe_nonneg
    rw [norm_neg]
    have hβ_le : |-2| * (1 / 2) *
        ‖L_inf (derivCLM 1 (by linarith : (s - 1) + 1 ≤ s) u)‖ ≤ ‖L_inf‖ * r := by
      rw [show |(-2 : ℝ)| * (1 / 2) = 1 by norm_num, one_mul]
      exact (L_inf.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (norm_derivCLM_le 1 _ u) (norm_nonneg L_inf)).trans
          (mul_le_mul_of_nonneg_left hu (norm_nonneg L_inf)))
    have hB1_le : ‖commB1L2 s hs u‖ ≤ 2 * ‖L_comm‖ * r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      simp only [commB1L2, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
      have h1 := L_comm.le_opNorm₂ (inclusion (by linarith : (s - 1) + 1 ≤ s) u)
        (derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
          (besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0) x))
      have hu_le : ‖inclusion (by linarith : (s - 1) + 1 ≤ s) u‖ ≤ r :=
        (norm_inclusion_le _ u).trans hu
      have hx_le : ‖derivCLM 1 (by linarith : ((s - 1) - 1) + 1 ≤ s - 1)
          (besselShiftCLM 1 (-(s - 1)) (by linarith : (s - 1) + -(s - 1) ≤ 0) x)‖ ≤ ‖x‖ :=
        (norm_derivCLM_le 1 _ _).trans (norm_besselShiftCLM_le 1 _ _ x)
      calc 2 * ‖L_comm (inclusion _ u) _‖
          ≤ 2 * (‖L_comm‖ * ‖inclusion (by linarith : (s - 1) + 1 ≤ s) u‖ *
              ‖derivCLM 1 _ (besselShiftCLM 1 (-(s - 1)) _ x)‖) :=
            mul_le_mul_of_nonneg_left h1 zero_le_two
        _ ≤ 2 * (‖L_comm‖ * r * ‖x‖) := by gcongr
        _ = 2 * ‖L_comm‖ * r * ‖x‖ := by ring
    dsimp [ω_r]; linarith

end Papers.arxiv_2309_06291
