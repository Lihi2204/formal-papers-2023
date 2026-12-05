module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Floor

/-!
# Controlled-Sensing Trajectory Space, Filtrations, and Control Policies

This module formalizes the sample space, observation/randomization processes, filtrations, and
admissible control policies `𝒜` for *Quickest Change Detection with Controlled Sensing*
(Section 2, `sec:prob_form`).

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».PathSpace`: trajectory space `ℕ → 𝓧 × ℝ` carrying `(Xₙ, Uₙ)` at each
  step (`U₀` at index `0`, with unused coordinate `0` pinned to a point mass in trajectory laws).
* `Papers.«arxiv-2310.17223».obs`, `Papers.«arxiv-2310.17223».randVar`,
  `Papers.«arxiv-2310.17223».obsFiltration`, `Papers.«arxiv-2310.17223».windowSigma`: observations,
  randomization variables, the observation filtration (`ℱ₀ = ⊥`, `ℱₙ = piLE n`), and window
  `σ`-algebras `ℱ_{m:n}`.
* `Papers.«arxiv-2310.17223».ControlPolicy`: admissible randomized adaptive policies `A ∈ 𝒜`, with
  concrete uniform sampler `unifAction` and `ControlPolicy.ofAdapted` embedding.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v

namespace Papers.arxiv_2310_17223

/-- Trajectory sample space `ℕ → 𝓧 × ℝ` carrying `(X_n, U_n)` at step `n`. -/
public abbrev PathSpace (𝓧 : Type u) : Type u :=
  ℕ → 𝓧 × ℝ

end Papers.arxiv_2310_17223

public section

namespace Papers.arxiv_2310_17223

/-! ### Observations, randomization variables, and filtrations -/

section Observations

variable {𝓧 : Type u}

/-- The observation coordinate `X_n` on `PathSpace 𝓧` (for `n ≥ 1`; index `0` is unused). -/
def obs (n : ℕ) (ω : PathSpace 𝓧) : 𝓧 :=
  (ω n).1

/-- Definitional formula for `obs`. -/
theorem obs_def (n : ℕ) : obs (𝓧 := 𝓧) n = fun ω ↦ (ω n).1 := by
  rfl

/-- Pointwise evaluation of `obs`. -/
@[simp]
theorem obs_apply (n : ℕ) (ω : PathSpace 𝓧) : obs n ω = (ω n).1 := by
  rfl

/-- The randomization variable `U_n` at step `n` on `PathSpace 𝓧`. -/
def randVar (n : ℕ) (ω : PathSpace 𝓧) : ℝ :=
  (ω n).2

/-- Definitional formula for `randVar`. -/
theorem randVar_def (n : ℕ) : randVar (𝓧 := 𝓧) n = fun ω ↦ (ω n).2 := by
  rfl

/-- Pointwise evaluation of `randVar`. -/
@[simp]
theorem randVar_apply (n : ℕ) (ω : PathSpace 𝓧) : randVar n ω = (ω n).2 := by
  rfl

end Observations

section Filtrations

/-- The paper filtration: `ℱ₀ = ⊥` is trivial and `ℱₙ = piLE n` for `n ≥ 1`. -/
def obsFiltration (𝓧 : Type u) [MeasurableSpace 𝓧] :
    Filtration ℕ (inferInstance : MeasurableSpace (PathSpace 𝓧)) where
  seq n := match n with
    | 0 => ⊥
    | k + 1 => Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) (k + 1)
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)).mono hij
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ k => exact (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)).le (k + 1)

variable {𝓧 : Type u} [MeasurableSpace 𝓧]

/-- At time `0`, `obsFiltration` is the trivial `σ`-algebra `⊥`. -/
@[simp]
theorem obsFiltration_zero : obsFiltration 𝓧 0 = ⊥ := by
  rfl

/-- At time `k + 1`, `obsFiltration` coincides with `Filtration.piLE (k + 1)`. -/
@[simp]
theorem obsFiltration_succ (k : ℕ) :
    obsFiltration 𝓧 (k + 1) = Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) (k + 1) := by
  rfl

/-- At any positive time `n ≥ 1`, `obsFiltration` coincides with `Filtration.piLE n`. -/
theorem obsFiltration_of_pos {n : ℕ} (hn : 1 ≤ n) :
    obsFiltration 𝓧 n = Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- `obs m` is measurable with respect to `obsFiltration 𝓧 n` whenever `m ≤ n` and `1 ≤ n`. -/
theorem measurable_obs_of_le {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    Measurable[obsFiltration 𝓧 n] (obs m) := by
  rw [obsFiltration_of_pos hn, Filtration.piLE_eq_comap_frestrictLe]
  have hproj : obs (𝓧 := 𝓧) m =
      fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) n ω ⟨m, Finset.mem_Iic.2 hmn⟩).1 := rfl
  rw [hproj]
  exact measurable_fst.comp ((measurable_pi_apply _).comp (comap_measurable _))

/-- `randVar m` is measurable with respect to `obsFiltration 𝓧 n` whenever `m ≤ n` and `1 ≤ n`. -/
theorem measurable_randVar_of_le {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    Measurable[obsFiltration 𝓧 n] (randVar m) := by
  rw [obsFiltration_of_pos hn, Filtration.piLE_eq_comap_frestrictLe]
  have hproj : randVar (𝓧 := 𝓧) m =
      fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) n ω ⟨m, Finset.mem_Iic.2 hmn⟩).2 := rfl
  rw [hproj]
  exact measurable_snd.comp ((measurable_pi_apply _).comp (comap_measurable _))

/-- Window `σ`-algebra `ℱ_{m:n} = σ(X_m, …, X_n, U_m, …, U_n)` (`eq:filtration2`). -/
@[instance_reducible]
def windowSigma (m n : ℕ) : MeasurableSpace (PathSpace 𝓧) :=
  ⨆ (k : ℕ) (_ : k ∈ Set.Icc m n),
    MeasurableSpace.comap (fun ω ↦ (obs k ω, randVar k ω)) inferInstance

/-- Definitional formula for `windowSigma`. -/
theorem windowSigma_def (m n : ℕ) :
    windowSigma (𝓧 := 𝓧) m n = ⨆ (k : ℕ) (_ : k ∈ Set.Icc m n),
      MeasurableSpace.comap (fun ω ↦ (obs k ω, randVar k ω)) inferInstance := by
  rfl

/-- `windowSigma m n ≤ obsFiltration 𝓧 n` whenever `1 ≤ m` and `m ≤ n`. -/
theorem windowSigma_le_obsFiltration {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    windowSigma (𝓧 := 𝓧) m n ≤ obsFiltration 𝓧 n := by
  refine iSup₂_le fun k hk ↦ ?_
  have hkn : k ≤ n := hk.2
  have hn : 1 ≤ n := hm.trans hmn
  exact ((measurable_obs_of_le hkn hn).prodMk (measurable_randVar_of_le hkn hn)).comap_le

end Filtrations

/-! ### Control policies and uniform action sampling -/

section ControlPolicies

/-- An admissible control policy `A ∈ 𝒜` (`ass:basic`): `A₁ = initAct U₀` is uniformly
distributed on `𝔸` under `uniformMeasure 0 1`, and for `n = k + 2`, `A_n = stepAct k (ω|_{≤ k+1})`
is measurable in `ℱ_{k+1}`. -/
@[ext]
structure ControlPolicy (𝓧 : Type u) (𝔸 : Type v) [MeasurableSpace 𝓧] [MeasurableSpace 𝔸] where
  /-- Initial action selector mapped from `U_0`. -/
  initAct : ℝ → 𝔸
  measurable_initAct : Measurable initAct
  map_initAct_uniform : (TauCeti.Probability.uniformMeasure 0 1).map initAct = uniformOn Set.univ
  /-- Adaptive step action selector at step `k + 2` from prefix `ω|_{≤ k+1}`. -/
  stepAct : (k : ℕ) → (Π _ : Finset.Iic (k + 1), 𝓧 × ℝ) → 𝔸
  measurable_stepAct : ∀ k, Measurable (stepAct k)

variable {𝓧 : Type u} {𝔸 : Type v} [MeasurableSpace 𝓧] [MeasurableSpace 𝔸]

/-- Action taken at step `n` (`n ≥ 1`, defaulting at unused index `0`) along trajectory `ω`. -/
noncomputable def ControlPolicy.act [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) :
    ℕ → PathSpace 𝓧 → 𝔸
  | 0, _ => Classical.arbitrary 𝔸
  | 1, ω => A.initAct (randVar 0 ω)
  | k + 2, ω => A.stepAct k (frestrictLe (k + 1) ω)

/-- `ControlPolicy.act` at time `1`. -/
@[simp]
theorem ControlPolicy.act_one [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) (ω : PathSpace 𝓧) :
    A.act 1 ω = A.initAct (randVar 0 ω) := by
  rfl

/-- `ControlPolicy.act` at time `k + 2`. -/
@[simp]
theorem ControlPolicy.act_add_two [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) (k : ℕ)
    (ω : PathSpace 𝓧) :
    A.act (k + 2) ω = A.stepAct k (frestrictLe (k + 1) ω) := by
  rfl

/-- `A.act (k + 2)` is `obsFiltration 𝓧 (k + 1)`-measurable. -/
theorem ControlPolicy.measurable_act_add_two [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) (k : ℕ) :
    Measurable[obsFiltration 𝓧 (k + 1)] (A.act (k + 2)) := by
  rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
  exact (A.measurable_stepAct k).comp (comap_measurable _)

/-- `A.act m` is `obsFiltration 𝓧 n`-measurable whenever `1 ≤ m ≤ n`. -/
theorem ControlPolicy.measurable_act_of_le [Nonempty 𝔸] (A : ControlPolicy 𝓧 𝔸) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Measurable[obsFiltration 𝓧 n] (A.act m) := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [obsFiltration_of_pos (by omega), Filtration.piLE_eq_comap_frestrictLe]
      have hproj : A.act 1 = fun ω : PathSpace 𝓧 ↦
          A.initAct (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) n ω
            ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩).2 := rfl
      rw [hproj]
      exact A.measurable_initAct.comp
        (measurable_snd.comp ((measurable_pi_apply _).comp (comap_measurable _)))
    | succ k =>
      exact (A.measurable_act_add_two k).mono
        ((obsFiltration 𝓧).mono (show k + 1 ≤ n by omega)) le_rfl

/-- Uniform index selector partitioning `[0, 1]` into `N` equal cells for `u ∈ ℝ`. -/
noncomputable def unifFin {N : ℕ} (hN : 0 < N) (u : ℝ) : Fin N :=
  ⟨min (Nat.floor (max u 0 * N)) (N - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩

private lemma measurable_unifFin {N : ℕ} (hN : 0 < N) : Measurable (unifFin hN) := by
  let g : ℕ → Fin N := fun m ↦
    ⟨min m (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
  have hg : Measurable g := Measurable.of_discrete
  have hcomp : unifFin hN = fun u : ℝ ↦ g (Nat.floor (max u 0 * N)) := rfl
  rw [hcomp]
  exact hg.comp (Measurable.comp (Nat.measurable_floor (R := ℝ))
    ((measurable_id.max measurable_const).mul_const _))

private lemma preimage_unifFin_inter_Ioc {N : ℕ} (hN : 0 < N) (i : Fin N) :
    unifFin hN ⁻¹' {i} ∩ Set.Ioc 0 1 =
      if (i : ℕ) + 1 < N then
        Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩ Set.Ioc 0 1
      else
        Set.Icc ((i : ℝ) / N) 1 ∩ Set.Ioc 0 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext u
  constructor
  · rintro ⟨hu_eq, hu0, hu1⟩
    simp only [unifFin, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff] at hu_eq
    have hmax : max u 0 = u := max_eq_left hu0.le
    split_ifs with hi_lt
    · have hfl_lt : Nat.floor (u * N) < N - 1 := by
        by_contra hge
        push Not at hge
        have : min (Nat.floor (u * N)) (N - 1) = N - 1 := min_eq_right hge
        rw [hmax] at hu_eq
        omega
      have hfl_eq : Nat.floor (u * N) = (i : ℕ) := by
        rw [hmax] at hu_eq
        exact (min_eq_left (Nat.le_of_lt hfl_lt)).symm.trans hu_eq
      have hlo : (i : ℝ) ≤ u * N := by
        rw [← hfl_eq]; exact Nat.floor_le (by positivity)
      have hhi : u * N < (i : ℝ) + 1 := by
        rw [← hfl_eq]; exact Nat.lt_floor_add_one _
      exact ⟨⟨(div_le_iff₀ hN_pos).mpr hlo, (lt_div_iff₀ hN_pos).mpr hhi⟩, hu0, hu1⟩
    · have hi_eq : (i : ℕ) = N - 1 := by omega
      have hge : N - 1 ≤ Nat.floor (u * N) := by
        rw [hmax] at hu_eq
        by_contra hlt
        push Not at hlt
        rw [min_eq_left hlt.le] at hu_eq
        omega
      have hlo : ((N - 1 : ℕ) : ℝ) ≤ u * N :=
        (Nat.cast_le.mpr hge).trans (Nat.floor_le (by positivity))
      have hi_cast : (i : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hi_eq
      exact ⟨⟨(div_le_iff₀ hN_pos).mpr (hi_cast ▸ hlo), hu1⟩, hu0, hu1⟩
  · intro hu
    split_ifs at hu with hi_lt
    · rcases hu with ⟨⟨hlo, hhi⟩, hu0, hu1⟩
      refine ⟨?_, hu0, hu1⟩
      have hmax : max u 0 = u := max_eq_left hu0.le
      have h1 : (i : ℝ) ≤ u * N := (div_le_iff₀ hN_pos).mp hlo
      have h2 : u * N < (i : ℝ) + 1 := (lt_div_iff₀ hN_pos).mp hhi
      have hfl_eq : Nat.floor (u * N) = i.1 :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, by exact_mod_cast h2⟩
      simp only [unifFin, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, hmax, hfl_eq]
      exact min_eq_left (by omega)
    · rcases hu with ⟨⟨hlo, _⟩, hu0, hu1⟩
      refine ⟨?_, hu0, hu1⟩
      have hmax : max u 0 = u := max_eq_left hu0.le
      have hi_eq : (i : ℕ) = N - 1 := by omega
      have h1 : ((N - 1 : ℕ) : ℝ) ≤ u * N := by
        rw [← hi_eq]; exact (div_le_iff₀ hN_pos).mp hlo
      have hle : N - 1 ≤ Nat.floor (u * N) := (Nat.le_floor_iff (by positivity)).mpr h1
      simp only [unifFin, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, hmax]
      rw [min_eq_right hle, hi_eq]

private lemma uniformMeasure_preimage_unifFin {N : ℕ} (hN : 0 < N) (i : Fin N) :
    TauCeti.Probability.uniformMeasure 0 1 (unifFin hN ⁻¹' {i}) = (N : ℝ≥0∞)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    preimage_unifFin_inter_Ioc hN i]
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hi1_le : ((i : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast (by omega : (i : ℕ) + 1 ≤ N)
  have hdiff : ((i : ℝ) + 1) / N - (i : ℝ) / N = (N : ℝ)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  split_ifs with hi_lt
  · have hsub1 : Set.Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N) ⊆
        Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩ Set.Ioc 0 1 := fun u hu ↦
      ⟨⟨hu.1.le, hu.2⟩, hi_nn.trans_lt hu.1, hu.2.le.trans hi1_le⟩
    have hsub2 : Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩ Set.Ioc 0 1 ⊆
        Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := fun _ hu ↦ ⟨hu.1.1, hu.1.2.le⟩
    have hvol_oo : volume (Set.Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) =
        ENNReal.ofReal (N : ℝ)⁻¹ := by
      rw [Real.volume_Ioo, hdiff]
    have hvol : volume (Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∩ Set.Ioc 0 1) =
        ENNReal.ofReal (N : ℝ)⁻¹ :=
      le_antisymm ((measure_mono hsub2).trans_eq (by rw [Real.volume_Icc, hdiff]))
        (hvol_oo.symm.trans_le (measure_mono hsub1))
    rw [hvol, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
  · have hi_eq : (i : ℕ) = N - 1 := by omega
    have h1_eq : 1 - (i : ℝ) / N = (N : ℝ)⁻¹ := by
      have hcast : ((i : ℝ) + 1) / N = 1 := by
        rw [div_eq_one_iff_eq hN_pos.ne']
        exact_mod_cast (by omega : (i : ℕ) + 1 = N)
      linarith
    have hsub1 : Set.Ioo ((i : ℝ) / N) 1 ⊆
        Set.Icc ((i : ℝ) / N) 1 ∩ Set.Ioc 0 1 := fun u hu ↦
      ⟨⟨hu.1.le, hu.2.le⟩, hi_nn.trans_lt hu.1, hu.2.le⟩
    have hsub2 : Set.Icc ((i : ℝ) / N) 1 ∩ Set.Ioc 0 1 ⊆ Set.Icc ((i : ℝ) / N) 1 :=
      fun _ hu ↦ hu.1
    have hvol_oo : volume (Set.Ioo ((i : ℝ) / N) 1) = ENNReal.ofReal (N : ℝ)⁻¹ := by
      rw [Real.volume_Ioo, h1_eq]
    have hvol : volume (Set.Icc ((i : ℝ) / N) 1 ∩ Set.Ioc 0 1) = ENNReal.ofReal (N : ℝ)⁻¹ :=
      le_antisymm ((measure_mono hsub2).trans_eq (by rw [Real.volume_Icc, h1_eq]))
        (hvol_oo.symm.trans_le (measure_mono hsub1))
    rw [hvol, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]

/-- Concrete uniform sampler `ℝ → 𝔸` pushing `uniformMeasure 0 1` to `uniformOn Set.univ`. -/
noncomputable def unifAction (𝔸 : Type v) [Fintype 𝔸] [Nonempty 𝔸] : ℝ → 𝔸 :=
  let e := Fintype.equivFin 𝔸
  fun u ↦ e.symm (unifFin Fintype.card_pos u)

/-- Definitional formula for `unifAction`. -/
theorem unifAction_def (𝔸 : Type v) [Fintype 𝔸] [Nonempty 𝔸] :
    unifAction 𝔸 = fun u ↦ (Fintype.equivFin 𝔸).symm (unifFin Fintype.card_pos u) := by
  rfl

/-- `unifAction 𝔸` is measurable for any measurable space structure on `𝔸`. -/
theorem measurable_unifAction [Fintype 𝔸] [Nonempty 𝔸] :
    Measurable (unifAction 𝔸) :=
  Measurable.of_discrete.comp (measurable_unifFin Fintype.card_pos)

/-- Pushing forward `uniformMeasure 0 1` along `unifAction 𝔸` gives `uniformOn Set.univ`. -/
theorem map_unifAction_uniform [Fintype 𝔸] [Nonempty 𝔸] [DiscreteMeasurableSpace 𝔸] :
    (TauCeti.Probability.uniformMeasure 0 1).map (unifAction 𝔸) = uniformOn Set.univ := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply measurable_unifAction (measurableSet_singleton a), uniformOn_univ,
    Measure.count_singleton, one_div]
  have hpre : unifAction 𝔸 ⁻¹' {a} =
      unifFin Fintype.card_pos ⁻¹' {(Fintype.equivFin 𝔸) a} := by
    ext u
    simp only [Set.mem_preimage, unifAction, Set.mem_singleton_iff]
    exact Equiv.symm_apply_eq (Fintype.equivFin 𝔸)
  rw [hpre, uniformMeasure_preimage_unifFin]

end ControlPolicies

section ExtendPrefix

variable {𝓧 : Type u}

/-- Canonical right inverse extending a prefix `x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ` to
`PathSpace 𝓧`. -/
noncomputable def extendPrefix [Nonempty 𝓧] (k : ℕ)
    (x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ) : PathSpace 𝓧 :=
  fun i ↦ if h : i ≤ k + 1 then x ⟨i, Finset.mem_Iic.2 h⟩ else (Classical.arbitrary 𝓧, 0)

private lemma frestrictLe_extendPrefix [Nonempty 𝓧] (k : ℕ)
    (x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ) :
    frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (k + 1) (extendPrefix k x) = x := by
  ext i
  · simp [frestrictLe_apply, extendPrefix, Finset.mem_Iic.1 i.2]
  · simp [frestrictLe_apply, extendPrefix, Finset.mem_Iic.1 i.2]

private lemma measurable_extendPrefix [MeasurableSpace 𝓧] [Nonempty 𝓧] (k : ℕ) :
    Measurable (extendPrefix (𝓧 := 𝓧) k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i ≤ k + 1
  · have heq : (fun x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ ↦ extendPrefix k x i) =
        fun x ↦ x ⟨i, Finset.mem_Iic.2 h⟩ := by
      ext x <;> simp [extendPrefix, h]
    rw [heq]
    exact measurable_pi_apply _
  · have heq : (fun x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ ↦ extendPrefix k x i) =
        fun _ ↦ (Classical.arbitrary 𝓧, 0) := by
      ext x <;> simp [extendPrefix, h]
    rw [heq]
    exact measurable_const

end ExtendPrefix

section AdaptedPolicy

variable {𝓧 : Type u} {𝔸 : Type v} [MeasurableSpace 𝓧] [MeasurableSpace 𝔸]

/-- Construct a `ControlPolicy` from an initial uniform sampler and an `obsFiltration`-adapted
sequence of actions `A_seq (k + 2)`. -/
noncomputable def ControlPolicy.ofAdapted [Nonempty 𝓧]
    (initAct : ℝ → 𝔸) (hinit_meas : Measurable initAct)
    (hinit_unif : (TauCeti.Probability.uniformMeasure 0 1).map initAct = uniformOn Set.univ)
    (A_seq : ℕ → PathSpace 𝓧 → 𝔸)
    (hA_meas : ∀ k, Measurable[obsFiltration 𝓧 (k + 1)] (A_seq (k + 2))) :
    ControlPolicy 𝓧 𝔸 where
  initAct := initAct
  measurable_initAct := hinit_meas
  map_initAct_uniform := hinit_unif
  stepAct k x := A_seq (k + 2) (extendPrefix k x)
  measurable_stepAct k :=
    ((hA_meas k).mono ((obsFiltration 𝓧).le (k + 1)) le_rfl).comp (measurable_extendPrefix k)

/-- `ControlPolicy.ofAdapted` reproduces `A_seq (k + 2)` identically on `PathSpace 𝓧`. -/
theorem ControlPolicy.ofAdapted_act_add_two [Nonempty 𝓧] [Nonempty 𝔸]
    [MeasurableSingletonClass 𝔸]
    (initAct : ℝ → 𝔸) (hinit_meas : Measurable initAct)
    (hinit_unif : (TauCeti.Probability.uniformMeasure 0 1).map initAct = uniformOn Set.univ)
    (A_seq : ℕ → PathSpace 𝓧 → 𝔸)
    (hA_meas : ∀ k, Measurable[obsFiltration 𝓧 (k + 1)] (A_seq (k + 2)))
    (k : ℕ) (ω : PathSpace 𝓧) :
    (ControlPolicy.ofAdapted initAct hinit_meas hinit_unif A_seq hA_meas).act (k + 2) ω =
      A_seq (k + 2) ω := by
  rw [ControlPolicy.act_add_two]
  change A_seq (k + 2) (extendPrefix k (frestrictLe (k + 1) ω)) = A_seq (k + 2) ω
  have hmeas := hA_meas k
  rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe] at hmeas
  exact hmeas.factorsThrough (by rw [frestrictLe_extendPrefix])

end AdaptedPolicy

end Papers.arxiv_2310_17223
