module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2307_03732.MultigraphObservables

/-!
# Preferential Attachment Random Multigraph Process and Doubly-Labeled Tree Coupling Space

Formalizes `(PASample, paMeasure)`, `paFiltration`, `paDist`, `sampleByDegree`, `paGraph`, and
`doublyLabeledTree` with `collapseRep` and `collapseGraph` from `arXiv:2307.03732v1`.

## Main declarations

- `Papers.«arxiv-2307.03732».unitUniform`, `Papers.«arxiv-2307.03732».stepMeasure`,
  `Papers.«arxiv-2307.03732».paMeasure`, `Papers.«arxiv-2307.03732».coinU`,
  `Papers.«arxiv-2307.03732».attachW`, `Papers.«arxiv-2307.03732».labelV`,
  `Papers.«arxiv-2307.03732».paFiltration`, `Papers.«arxiv-2307.03732».paDist`,
  `Papers.«arxiv-2307.03732».sampleByDegree`, `Papers.«arxiv-2307.03732».paGraph`,
  `Papers.«arxiv-2307.03732».doublyLabeledTree`, `Papers.«arxiv-2307.03732».collapseRep`,
  `Papers.«arxiv-2307.03732».collapseGraph`, `Papers.«arxiv-2307.03732».paGraphLaw`,
  `Papers.«arxiv-2307.03732».collapseGraphLaw`, `Papers.«arxiv-2307.03732».paProcessLaw`,
  `Papers.«arxiv-2307.03732».collapseProcessLaw`.

## Source correspondence

Corresponds to `{intro,treeprocess}.tex` (`arXiv:2307.03732v1`):
`\label{def:pi}` (`paDist`, `sampleByDegree`, `paGraph`) and `\label{prop:gcoupling}` setup.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

/-! ### 1. Canonical Sample Space, Coordinate Laws, Independence, and Prefix Filtration -/

/-- Scoped discrete measurable space on `Graph α β` for finite-range multigraph random variables. -/
scoped instance instMeasurableSpaceGraph {α β : Type*} :
    MeasurableSpace (Graph α β) := ⊤
/-- Uniform probability measure on $[0, 1]$, defined as `volume.restrict (Icc 0 1)`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
lemma unitUniform_def : unitUniform = volume.restrict (Icc (0 : ℝ) 1) := by rfl
/-- `unitUniform` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := by
  refine ⟨?_⟩; rw [unitUniform_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
/-- Measure of $(-\infty, p]$ under `unitUniform` for $p \in [0, 1]$. -/
theorem unitUniform_Iic {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    unitUniform (Iic p) = ENNReal.ofReal p := by
  have hinter : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
  rw [unitUniform_def, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]
/-- Real-valued probability of $(-\infty, p]$ under `unitUniform` for $p \in [0, 1]$. -/
theorem unitUniform_real_Iic {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : unitUniform.real (Iic p) = p := by
  rw [measureReal_def, unitUniform_Iic hp, ENNReal.toReal_ofReal hp.1]
/-- Real-valued probability of $[a, b)$ under `unitUniform` for $0 \le a \le b \le 1$. -/
theorem unitUniform_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniform.real (Ico a b) = b - a := by
  have hinter : Ico a b ∩ Icc (0 : ℝ) 1 = Ico a b :=
    inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans hx.1, hx.2.le.trans hb⟩
  rw [measureReal_def, unitUniform_def, Measure.restrict_apply measurableSet_Ico, hinter,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
/-- Almost every point under `unitUniform` lies in $[0, 1]$. -/
theorem ae_mem_Icc_unitUniform : ∀ᵐ x ∂unitUniform, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc
/-- Per-step sample space `Fin 3 → ℝ` carrying the coin, attachment, and ghost-label uniforms. -/
abbrev StepSample : Type := Fin 3 → ℝ
/-- Product uniform probability measure on `StepSample`. -/
noncomputable def stepMeasure : Measure StepSample := Measure.pi fun _ : Fin 3 ↦ unitUniform
lemma stepMeasure_def : stepMeasure = Measure.pi fun _ : Fin 3 ↦ unitUniform := by rfl
/-- `stepMeasure` is a probability measure on `StepSample`. -/
instance instIsProbabilityMeasureStepMeasure : IsProbabilityMeasure stepMeasure :=
  stepMeasure_def ▸ inferInstance
/-- The three coordinates of `StepSample` are mutually independent under `stepMeasure`. -/
theorem iIndepFun_stepMeasure_eval :
    iIndepFun (fun (i : Fin 3) (x : StepSample) ↦ x i) stepMeasure := by
  rw [stepMeasure_def, ← Measure.infinitePi_eq_pi]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
/-- Countable product sample space `ℕ → StepSample` driving all steps of the PA process. -/
abbrev PASample : Type := ℕ → StepSample
/-- Infinite product probability measure on `PASample` with i.i.d. `stepMeasure` marginals. -/
noncomputable def paMeasure : Measure PASample := Measure.infinitePi fun _ : ℕ ↦ stepMeasure
lemma paMeasure_def : paMeasure = Measure.infinitePi fun _ : ℕ ↦ stepMeasure := by rfl
/-- `paMeasure` is a probability measure on `PASample`. -/
instance instIsProbabilityMeasurePaMeasure : IsProbabilityMeasure paMeasure :=
  paMeasure_def ▸ inferInstance
/-- Step-$s$ coin uniform coordinate $U_s(\omega) = \omega(s)(0)$. -/
@[expose] def coinU (s : ℕ) (ω : PASample) : ℝ := ω s 0
lemma coinU_def (s : ℕ) (ω : PASample) : coinU s ω = ω s 0 := by rfl
/-- Step-$s$ primary attachment uniform coordinate $W_s(\omega) = \omega(s)(1)$. -/
@[expose] def attachW (s : ℕ) (ω : PASample) : ℝ := ω s 1
lemma attachW_def (s : ℕ) (ω : PASample) : attachW s ω = ω s 1 := by rfl
/-- Step-$s$ secondary/ghost-label uniform coordinate $V_s(\omega) = \omega(s)(2)$. -/
@[expose] def labelV (s : ℕ) (ω : PASample) : ℝ := ω s 2
lemma labelV_def (s : ℕ) (ω : PASample) : labelV s ω = ω s 2 := by rfl
/-- Borel measurability of `coinU s` on `PASample`. -/
theorem measurable_coinU (s : ℕ) : Measurable (coinU s) := by unfold coinU; fun_prop
/-- Borel measurability of `attachW s` on `PASample`. -/
theorem measurable_attachW (s : ℕ) : Measurable (attachW s) := by unfold attachW; fun_prop
/-- Borel measurability of `labelV s` on `PASample`. -/
theorem measurable_labelV (s : ℕ) : Measurable (labelV s) := by unfold labelV; fun_prop
/-- The step projections `ω ↦ ω s` are mutually independent under `paMeasure`. -/
theorem iIndepFun_paMeasure_step : iIndepFun (fun (s : ℕ) (ω : PASample) ↦ ω s) paMeasure :=
  iIndepFun_infinitePi fun _ ↦ measurable_id
/-- All scalar coordinates `(s, i) ↦ ω s i` are mutually independent under `paMeasure`. -/
theorem iIndepFun_paMeasure_coord :
    iIndepFun (fun (p : ℕ × Fin 3) (ω : PASample) ↦ ω p.1 p.2) paMeasure := by
  rw [paMeasure_def]; simp_rw [stepMeasure_def, ← Measure.infinitePi_eq_pi]
  exact iIndepFun_uncurry_infinitePi' (fun _ _ ↦ unitUniform) fun _ _ ↦ measurable_id
/-- Each step projection `ω ↦ ω s` has law `stepMeasure` under `paMeasure`. -/
theorem hasLaw_paMeasure_step (s : ℕ) : HasLaw (fun ω : PASample ↦ ω s) stepMeasure paMeasure :=
  ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
private lemma hasLaw_coord (s : ℕ) (i : Fin 3) :
    HasLaw (fun ω : PASample ↦ ω s i) unitUniform paMeasure :=
  ⟨((measurable_pi_apply i).comp (measurable_pi_apply s)).aemeasurable, by
    change (paMeasure.map ((fun x : StepSample ↦ x i) ∘ fun ω : PASample ↦ ω s)) = unitUniform
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply s),
      (hasLaw_paMeasure_step s).map_eq, stepMeasure_def, (measurePreserving_eval _ i).map_eq]⟩
/-- `coinU s` has law `unitUniform` under `paMeasure`. -/
theorem hasLaw_coinU (s : ℕ) : HasLaw (coinU s) unitUniform paMeasure := hasLaw_coord s 0
/-- `attachW s` has law `unitUniform` under `paMeasure`. -/
theorem hasLaw_attachW (s : ℕ) : HasLaw (attachW s) unitUniform paMeasure := hasLaw_coord s 1
/-- `labelV s` has law `unitUniform` under `paMeasure`. -/
theorem hasLaw_labelV (s : ℕ) : HasLaw (labelV s) unitUniform paMeasure := hasLaw_coord s 2
/-- The coin event `{ω | coinU s ω ≤ p}` has `paMeasure.real` equal to $p$ for $p \in [0, 1]$. -/
theorem paMeasure_real_coinU_le {s : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    paMeasure.real {ω : PASample | coinU s ω ≤ p} = p := by
  have hmap : paMeasure {ω : PASample | coinU s ω ≤ p} = unitUniform (Iic p) := by
    rw [← (hasLaw_coinU s).map_eq, Measure.map_apply (measurable_coinU s) measurableSet_Iic]; rfl
  rw [measureReal_def, hmap, ← measureReal_def, unitUniform_real_Iic hp]
/-- Prefix projection onto steps `0, 1, ..., n` on `PASample`. -/
def paPrefix (n : ℕ) (ω : PASample) : Fin (n + 1) → StepSample := fun i ↦ ω i.1
lemma paPrefix_def (n : ℕ) (ω : PASample) : paPrefix n ω = fun i ↦ ω i.1 := by rfl
lemma paPrefix_apply (n : ℕ) (ω : PASample) (i : Fin (n + 1)) : paPrefix n ω i = ω i.1 := by
  rfl
/-- Measurability of `paPrefix n` on `PASample`. -/
theorem measurable_paPrefix (n : ℕ) : Measurable (paPrefix n) := by unfold paPrefix; fun_prop
private def paUnprefix (n : ℕ) (y : Fin (n + 1) → StepSample) : PASample :=
  fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else fun _ ↦ 0
private lemma measurable_paUnprefix (n : ℕ) : Measurable (paUnprefix n) :=
  measurable_pi_iff.mpr fun k ↦ if hk : k < n + 1 then by
    simpa [paUnprefix, hk] using measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1))
  else by simp [paUnprefix, hk, measurable_const]
/-- Natural prefix filtration $\mathcal{F}_n = \sigma(\omega_0, \dots, \omega_n)$ on `PASample`. -/
def paFiltration : Filtration ℕ (inferInstance : MeasurableSpace PASample) where
  seq n := MeasurableSpace.comap (paPrefix n) inferInstance
  mono' m n hmn := by
    have hcomp : paPrefix m =
        (fun (y : Fin (n + 1) → StepSample) (i : Fin (m + 1)) ↦
          y ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ i.2 |>.trans hmn)⟩) ∘ paPrefix n := rfl
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comap_le
  le' n := (measurable_paPrefix n).comap_le
lemma paFiltration_apply (n : ℕ) : paFiltration n = .comap (paPrefix n) inferInstance := by rfl
/-- Any measurable map on `PASample` invariant under agreeing prefixes up to `n` is
`paFiltration n`-measurable. -/
theorem measurable_paFiltration_of_prefix_eq {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : PASample → α} (hF : Measurable F)
    (hpref : ∀ ω₁ ω₂ : PASample, (∀ i ≤ n, ω₁ i = ω₂ i) → F ω₁ = F ω₂) :
    Measurable[paFiltration n] F := by
  have hfactor : F = (F ∘ paUnprefix n) ∘ paPrefix n := funext fun ω ↦
    hpref ω (paUnprefix n (paPrefix n ω)) fun i hi ↦ by
      simp [paUnprefix, paPrefix, Nat.lt_succ_of_le hi]
  rw [hfactor, paFiltration_apply]
  exact fun s hs ↦ ⟨(F ∘ paUnprefix n) ⁻¹' s, hF.comp (measurable_paUnprefix n) hs, rfl⟩
/-- Step `n + 1` of `PASample` is independent of the prefix `(ω 0, ..., ω n)` under `paMeasure`. -/
theorem indepFun_step_succ_paPrefix (n : ℕ) :
    IndepFun (fun ω : PASample ↦ ω (n + 1)) (paPrefix n) paMeasure := by
  let S : Finset ℕ := {n + 1}; let T : Finset ℕ := Finset.range (n + 1)
  exact (iIndepFun_paMeasure_step.indepFun_finset S T (by simp [S, T])
    fun s ↦ measurable_pi_apply s).comp (measurable_pi_apply (⟨n + 1, by simp [S]⟩ : S))
    (measurable_pi_iff.mpr fun i : Fin (n + 1) ↦
      measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : T))

/-! ### 2. Degree-Proportional Distribution $\pi_G$ and Cumulative Selector `sampleByDegree` -/

/-- Degree-proportional distribution $\pi_G(v) = \deg_G(v) / \sum_{w \in V(G)} \deg_G(w)$. -/
noncomputable def paDist (G : Graph ℕ ℕ) (v : ℕ) : ℝ := by
  classical exact
    if h : V(G).Finite then (G.degree v : ℝ) / ∑ w ∈ h.toFinset, (G.degree w : ℝ) else 0
lemma paDist_def (G : Graph ℕ ℕ) (v : ℕ) : paDist G v = by
  classical exact
    if h : V(G).Finite then (G.degree v : ℝ) / ∑ w ∈ h.toFinset, (G.degree w : ℝ) else 0 := by rfl
/-- Nonnegativity of `paDist G v`. -/
theorem paDist_nonneg (G : Graph ℕ ℕ) (v : ℕ) : 0 ≤ paDist G v := by
  rw [paDist_def]; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · exact le_rfl
/-- When `V(G)` is finite with positive total degree, `paDist G` sums to $1$ over `V(G)`. -/
theorem sum_paDist_eq_one {G : Graph ℕ ℕ} (hV : V(G).Finite)
    (hpos : 0 < ∑ w ∈ hV.toFinset, G.degree w) : ∑ v ∈ hV.toFinset, paDist G v = 1 := by
  have hposR : (0 : ℝ) < ∑ w ∈ hV.toFinset, (G.degree w : ℝ) := by exact_mod_cast hpos
  have hc : ∀ v ∈ hV.toFinset, paDist G v =
      (G.degree v : ℝ) / ∑ w ∈ hV.toFinset, (G.degree w : ℝ) := fun v _ ↦ by
    rw [paDist_def]; simp [hV]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_div, div_self hposR.ne']
/-- Cumulative degree sum $\sum_{w=1}^{u-1} \deg_G(w)$ over $\{1, \dots, u - 1\}$. -/
noncomputable def cumDegree (G : Graph ℕ ℕ) (u : ℕ) : ℕ := ∑ w ∈ Finset.Ico 1 u, G.degree w
lemma cumDegree_def (G : Graph ℕ ℕ) (u : ℕ) :
    cumDegree G u = ∑ w ∈ Finset.Ico 1 u, G.degree w := by rfl
@[simp] lemma cumDegree_one (G : Graph ℕ ℕ) : cumDegree G 1 = 0 := by simp [cumDegree]
/-- One-step recursion `cumDegree G (u + 1) = cumDegree G u + G.degree u` for `1 ≤ u`. -/
theorem cumDegree_succ {G : Graph ℕ ℕ} {u : ℕ} (hu : 1 ≤ u) :
    cumDegree G (u + 1) = cumDegree G u + G.degree u := Finset.sum_Ico_succ_top hu G.degree
/-- Monotonicity of `cumDegree G`. -/
theorem cumDegree_mono (G : Graph ℕ ℕ) : Monotone (cumDegree G) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)
/-- Cumulative-degree interval selector sampling $u \in \{1, \dots, t\}$ from $x \in [0, 1)$. -/
@[expose] noncomputable def sampleByDegree (G : Graph ℕ ℕ) (t : ℕ) (x : ℝ) : ℕ := by
  classical
  let D := cumDegree G (t + 1)
  exact if D = 0 ∨ x < 0 ∨ 1 ≤ x then 1 else
    let S := (Finset.Icc 1 t).filter fun u ↦ x < (cumDegree G (u + 1) : ℝ) / (D : ℝ)
    if h : S.Nonempty then S.min' h else 1
/-- When `0 < cumDegree G (t + 1)`, `sampleByDegree G t x` always lies in `{1, ..., t}`. -/
theorem sampleByDegree_mem_Icc {G : Graph ℕ ℕ} {t : ℕ} (hD : 0 < cumDegree G (t + 1)) (x : ℝ) :
    1 ≤ sampleByDegree G t x ∧ sampleByDegree G t x ≤ t := by
  have ht : 1 ≤ t := by by_contra hlt; have ht0 : t = 0 := (by omega); simp [ht0] at hD
  dsimp only [sampleByDegree]; split_ifs with _ hne
  exacts [⟨le_rfl, ht⟩, Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ (Finset.min'_mem _ hne)),
    ⟨le_rfl, ht⟩]
/-- Interval characterization of `sampleByDegree G t x = u` for $x \in [0, 1)$ and
$u \in \{1, \dots, t\}$ when `0 < cumDegree G (t + 1)`. -/
theorem sampleByDegree_eq_iff_mem_Ico {G : Graph ℕ ℕ} {t u : ℕ} {x : ℝ}
    (hD : 0 < cumDegree G (t + 1)) (hx : x ∈ Ico (0 : ℝ) 1) (hu : u ∈ Finset.Icc 1 t) :
    sampleByDegree G t x = u ↔
      x ∈ Ico ((cumDegree G u : ℝ) / (cumDegree G (t + 1) : ℝ))
        ((cumDegree G (u + 1) : ℝ) / (cumDegree G (t + 1) : ℝ)) := by
  classical
  set D := cumDegree G (t + 1); have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : 1 ≤ t := (Finset.mem_Icc.mp hu).1.trans (Finset.mem_Icc.mp hu).2
  have hnotbad : ¬ (D = 0 ∨ x < 0 ∨ 1 ≤ x) := by push Not; exact ⟨hD.ne', hx.1, hx.2⟩
  let S := (Finset.Icc 1 t).filter fun w ↦ x < (cumDegree G (w + 1) : ℝ) / (D : ℝ)
  have hne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, le_rfl⟩,
    by rw [div_self hDR.ne']; exact hx.2⟩⟩
  have heq : sampleByDegree G t x = S.min' hne := by
    simp only [sampleByDegree, D, hnotbad, ↓reduceIte, S, hne, ↓reduceDIte]
  obtain ⟨hu₀_Icc, hup₀⟩ := Finset.mem_filter.mp (Finset.min'_mem S hne)
  have hlow₀ : (cumDegree G (S.min' hne) : ℝ) / (D : ℝ) ≤ x := by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hu₀_Icc).1 with heq1 | hgt1
    · rw [← heq1, cumDegree_one, Nat.cast_zero, zero_div]; exact hx.1
    · have hpred : S.min' hne - 1 ∈ Finset.Icc 1 t := by rw [Finset.mem_Icc] at hu₀_Icc ⊢; omega
      have hge : ¬ x < (cumDegree G (S.min' hne - 1 + 1) : ℝ) / (D : ℝ) := fun hlt ↦ by
        have := Finset.min'_le S _ (Finset.mem_filter.mpr ⟨hpred, hlt⟩); omega
      rw [Nat.sub_add_cancel (by omega)] at hge; exact not_lt.mp hge
  rw [heq]; refine ⟨fun h ↦ h ▸ ⟨hlow₀, hup₀⟩, fun hxu ↦ ?_⟩
  have hle := Finset.min'_le S u (Finset.mem_filter.mpr ⟨hu, hxu.2⟩)
  by_contra hne'; have hlt : S.min' hne + 1 ≤ u := Nat.succ_le_of_lt (lt_of_le_of_ne hle hne')
  linarith [hup₀, hxu.1, div_le_div_of_nonneg_right
    (by exact_mod_cast cumDegree_mono G hlt : (cumDegree G (S.min' hne + 1) : ℝ) ≤ cumDegree G u)
    hDR.le]
/-- When `1 ∈ V(G)` and `0 < cumDegree G (t + 1)`, `sampleByDegree G t x` lies in `V(G)`. -/
theorem sampleByDegree_mem_vertexSet {G : Graph ℕ ℕ} {t : ℕ} (h1 : 1 ∈ V(G))
    (hD : 0 < cumDegree G (t + 1)) (x : ℝ) : sampleByDegree G t x ∈ V(G) := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · have hu := Finset.mem_Icc.mpr (sampleByDegree_mem_Icc hD x)
    have hI := (sampleByDegree_eq_iff_mem_Ico hD hx hu).mp rfl
    have hlt := hI.1.trans_lt hI.2
    rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hD), Nat.cast_lt,
      cumDegree_succ (Finset.mem_Icc.mp hu).1] at hlt
    by_contra hnotMem; rw [G.degree_eq_zero_of_notMem hnotMem, add_zero] at hlt; exact hlt.false
  · rw [mem_Ico, not_and_or, not_le, not_lt] at hx
    simpa [sampleByDegree, Or.inr hx] using h1
/-- Under `unitUniform`, `sampleByDegree G t` selects $u \in \{1, \dots, t\}$ with probability
$\deg_G(u) / \mathrm{cumDegree}(G, t + 1)$. -/
theorem unitUniform_real_sampleByDegree_eq {G : Graph ℕ ℕ} {t u : ℕ}
    (hD : 0 < cumDegree G (t + 1)) (hu : u ∈ Finset.Icc 1 t) :
    unitUniform.real {x : ℝ | sampleByDegree G t x = u} =
      (G.degree u : ℝ) / (cumDegree G (t + 1) : ℝ) := by
  set D := cumDegree G (t + 1); have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : unitUniform {1} = 0 := le_zero_iff.mp <|
    (Measure.restrict_apply_le (Icc (0 : ℝ) 1) {(1 : ℝ)}).trans_eq Real.volume_singleton
  have hae : ({x : ℝ | sampleByDegree G t x = u} : Set ℝ) =ᵐ[unitUniform]
      Ico ((cumDegree G u : ℝ) / (D : ℝ)) ((cumDegree G (u + 1) : ℝ) / (D : ℝ)) := by
    filter_upwards [ae_mem_Icc_unitUniform,
      ae_iff.mpr (by simpa using h1 : unitUniform {x | ¬x ≠ 1} = 0)] with x hx hx1
    exact sampleByDegree_eq_iff_mem_Ico hD ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩ hu
  have hab : (cumDegree G u : ℝ) / (D : ℝ) ≤ (cumDegree G (u + 1) : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast cumDegree_mono G (Nat.le_succ u)) hDR.le
  have hb1 : (cumDegree G (u + 1) : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDR).mpr
    (by exact_mod_cast cumDegree_mono G (Nat.succ_le_succ (Finset.mem_Icc.mp hu).2))
  rw [measureReal_congr hae, unitUniform_real_Ico (by positivity) hab hb1,
    cumDegree_succ (Finset.mem_Icc.mp hu).1]; push_cast; ring
/-- Borel measurability of `sampleByDegree G t : ℝ → ℕ`. -/
theorem measurable_sampleByDegree (G : Graph ℕ ℕ) (t : ℕ) : Measurable (sampleByDegree G t) := by
  classical
  by_cases hD : 0 < cumDegree G (t + 1)
  · intro T _
    rw [show sampleByDegree G t ⁻¹' T =
        ⋃ u ∈ (Finset.Icc 1 t).filter (· ∈ T), sampleByDegree G t ⁻¹' {u} by
      ext x; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_Icc,
        mem_singleton_iff]
      exact ⟨fun hx ↦ ⟨_, ⟨sampleByDegree_mem_Icc hD x, hx⟩, rfl⟩, fun ⟨_, ⟨_, hu⟩, h⟩ ↦ h ▸ hu⟩]
    refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
    have hu_Icc := Finset.mem_of_mem_filter u hu
    have hb1 : (cumDegree G (u + 1) : ℝ) / (cumDegree G (t + 1) : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hD)).mpr
        (by exact_mod_cast cumDegree_mono G (Nat.succ_le_succ (Finset.mem_Icc.mp hu_Icc).2))
    rw [show sampleByDegree G t ⁻¹' {u} =
        Ico ((cumDegree G u : ℝ) / (cumDegree G (t + 1) : ℝ))
          ((cumDegree G (u + 1) : ℝ) / (cumDegree G (t + 1) : ℝ)) ∪
          if u = 1 then (Ico (0 : ℝ) 1)ᶜ else ∅ by
      ext x; by_cases hx : x ∈ Ico (0 : ℝ) 1
      · simp [hx, sampleByDegree_eq_iff_mem_Ico hD hx hu_Icc]
      · have hout : sampleByDegree G t x = 1 := by
          rw [mem_Ico, not_and_or, not_le, not_lt] at hx; simp [sampleByDegree, Or.inr hx]
        have hnotI : x ∉ Ico ((cumDegree G u : ℝ) / (cumDegree G (t + 1) : ℝ))
            ((cumDegree G (u + 1) : ℝ) / (cumDegree G (t + 1) : ℝ)) := fun h ↦
          hx ⟨(by positivity : (0 : ℝ) ≤ _).trans h.1, h.2.trans_le hb1⟩
        by_cases hu1 : u = 1 <;> simp [hout, hx, hnotI, hu1, Ne.symm]]
    exact measurableSet_Ico.union (by split_ifs; exacts [measurableSet_Ico.compl, .empty])
  · rw [show sampleByDegree G t = fun _ ↦ 1 from
      funext fun _ ↦ by simp [sampleByDegree, show cumDegree G (t + 1) = 0 by omega]]
    exact measurable_const

/-! ### 3. Inductive PA Process $G_t(f)$ and Doubly-Labeled Tree Coupling $\mathcal{T}_t$ -/

private def MeasFinite {α β : Type*} [MeasurableSpace α] (F : α → β) : Prop :=
  (range F).Finite ∧ ∀ b : β, MeasurableSet (F ⁻¹' {b})
private lemma MeasFinite.measurable_top {α β : Type*} [MeasurableSpace α] {F : α → β}
    (hF : MeasFinite F) : @Measurable α β _ ⊤ F := fun T _ ↦ by
  classical
  rw [show F ⁻¹' T = ⋃ b ∈ hF.1.toFinset.filter (· ∈ T), F ⁻¹' {b} by ext a; simp]
  exact Finset.measurableSet_biUnion _ fun b _ ↦ hF.2 b
private lemma measFinite_const {α β : Type*} [MeasurableSpace α] (c : β) :
    MeasFinite (fun _ : α ↦ c) := ⟨(finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl),
  fun b ↦ by by_cases h : c = b <;> simp [h]⟩
private lemma MeasFinite.bind {α β₁ β₂ : Type*} [MeasurableSpace α] {F₁ : α → β₁}
    {F₂ : β₁ → α → β₂} (h₁ : MeasFinite F₁) (h₂ : ∀ b₁, MeasFinite (F₂ b₁)) :
    MeasFinite (fun a ↦ F₂ (F₁ a) a) := by
  classical refine ⟨(h₁.1.biUnion fun b₁ _ ↦ (h₂ b₁).1).subset
    (by rintro _ ⟨a, rfl⟩; exact mem_biUnion (mem_range_self a) (mem_range_self a)), fun b₂ ↦ ?_⟩
  rw [show (fun a ↦ F₂ (F₁ a) a) ⁻¹' {b₂} =
      ⋃ b₁ ∈ h₁.1.toFinset, (F₁ ⁻¹' {b₁} ∩ F₂ b₁ ⁻¹' {b₂}) by
    ext a; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Finite.mem_toFinset, mem_range,
      mem_inter_iff]
    exact ⟨fun h ↦ ⟨F₁ a, ⟨a, rfl⟩, rfl, h⟩, fun ⟨b₁, _, hb₁, hb₂⟩ ↦ hb₁.symm ▸ hb₂⟩]
  exact h₁.1.toFinset.measurableSet_biUnion fun b₁ _ ↦ (h₁.2 b₁).inter ((h₂ b₁).2 b₂)
private lemma MeasFinite.ite {α β : Type*} [MeasurableSpace α] (p : α → Prop) [DecidablePred p]
    (hp : MeasurableSet {a | p a}) {F₁ F₂ : α → β} (h₁ : MeasFinite F₁) (h₂ : MeasFinite F₂) :
    MeasFinite (fun a ↦ if p a then F₁ a else F₂ a) :=
  ⟨(h₁.1.union h₂.1).subset fun _ ⟨a, ha⟩ ↦ by rw [← ha]; by_cases h : p a <;> simp [h], fun b ↦ by
    rw [show (fun a ↦ if p a then F₁ a else F₂ a) ⁻¹' {b} =
        ({a | p a} ∩ F₁ ⁻¹' {b}) ∪ ({a | p a}ᶜ ∩ F₂ ⁻¹' {b}) by
      ext a; by_cases h : p a <;> simp [h]]
    exact (hp.inter (h₁.2 b)).union (hp.compl.inter (h₂.2 b))⟩
private lemma measFinite_sampleByDegree (G : Graph ℕ ℕ) (s : ℕ) {g : PASample → ℝ}
    (hg : Measurable g) : MeasFinite (fun ω ↦ sampleByDegree G s (g ω)) := by
  refine ⟨(Finset.finite_toSet (Finset.Icc 1 (max 1 s))).subset fun _ ⟨ω, hω⟩ ↦ ?_,
    fun k ↦ ((measurable_sampleByDegree G s).comp hg) (measurableSet_singleton k)⟩
  rw [← hω]; by_cases hD : 0 < cumDegree G (s + 1)
  · have := sampleByDegree_mem_Icc hD (g ω); simp only [Finset.mem_coe, Finset.mem_Icc]; omega
  · simp [sampleByDegree, show cumDegree G (s + 1) = 0 by omega]
private lemma connected_addLink {α β : Type*} {G : Graph α β} (hG : G.Connected) {e : β}
    (he : e ∉ E(G)) {u : α} (hu : u ∈ V(G)) (v : α) : (addLink G e u v).Connected := by
  have hle := le_addLink G e u v
  refine connected_of_exists_walk_from_root (hle.vertexSet_mono hu) fun x hx ↦ ?_
  rw [vertexSet_addLink he] at hx; rcases mem_insert_iff.mp hx with rfl | rfl | hxG
  exacts [⟨.nil⟩, ⟨((isLink_addLink he u x).mpr (Or.inl ⟨rfl, rfl⟩)).toWalk⟩,
    (hG.reachable hu hxG).elim fun p ↦ ⟨p.mapLe hle⟩]
/-- Initial multigraph $G_0 = G_1 = \mathcal{T}_1$: a single vertex `1` with self-loop `1`. -/
@[expose] noncomputable def initialPAGraph : Graph ℕ ℕ := Graph.bouquet 1 {1}
@[simp] lemma vertexSet_initialPAGraph : V(initialPAGraph) = {1} := Graph.vertexSet_bouquet 1 {1}
@[simp] lemma edgeSet_initialPAGraph : E(initialPAGraph) = {1} := by simp [initialPAGraph]
@[simp] lemma degree_initialPAGraph_one : initialPAGraph.degree 1 = 2 := by
  rw [initialPAGraph, Graph.degree_bouquet 1 (finite_singleton 1), ncard_singleton]
/-- Edge `1` is a self-loop at vertex `1` in `initialPAGraph`. -/
theorem isLoopAt_initialPAGraph : initialPAGraph.IsLoopAt 1 1 := by simp [initialPAGraph]
/-- `initialPAGraph` is connected. -/
theorem connected_initialPAGraph : initialPAGraph.Connected :=
  connected_of_exists_walk_from_root (x₀ := 1) (by simp) fun x hx ↦ by
    rw [vertexSet_initialPAGraph, mem_singleton_iff] at hx; subst hx; exact ⟨.nil⟩
/-- Inductive preferential attachment multigraph process $G_t(f)$ on `PASample`. -/
noncomputable def paGraph (f : ℝ → ℝ) : ℕ → PASample → Graph ℕ ℕ
  | 0, _ | 1, _ => initialPAGraph
  | s + 2, ω => let G := paGraph f (s + 1) ω; let u := sampleByDegree G (s + 1) (attachW (s + 2) ω)
    if coinU (s + 2) ω ≤ f (((s + 2 : ℕ) : ℝ)) then addLink G (s + 2) u (s + 2)
    else addLink G (s + 2) u (sampleByDegree G (s + 1) (labelV (s + 2) ω))
@[simp] lemma paGraph_zero (f : ℝ → ℝ) (ω : PASample) : paGraph f 0 ω = initialPAGraph := by rfl
@[simp] lemma paGraph_one (f : ℝ → ℝ) (ω : PASample) : paGraph f 1 ω = initialPAGraph := by rfl
/-- One-step recursion of `paGraph f (s + 1) ω` for `1 ≤ s`. -/
theorem paGraph_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    paGraph f (s + 1) ω =
      let u := sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω)
      if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then addLink (paGraph f s ω) (s + 1) u (s + 1)
      else addLink (paGraph f s ω) (s + 1) u
        (sampleByDegree (paGraph f s ω) s (labelV (s + 1) ω)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
private lemma paInv (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    V(paGraph f t ω) = {1} ∪ {s : ℕ | 2 ≤ s ∧ s ≤ t ∧ coinU s ω ≤ f (s : ℝ)} ∧
      E(paGraph f t ω) = ↑(Finset.Icc 1 (max 1 t)) ∧
      cumDegree (paGraph f t ω) (max 1 t + 1) = 2 * max 1 t ∧
      (paGraph f t ω).Connected ∧ (paGraph f t ω).IsLoopAt 1 1 := by
  have hbase : ∀ k : ℕ, k ≤ 1 → V(initialPAGraph) =
      {1} ∪ {s : ℕ | 2 ≤ s ∧ s ≤ k ∧ coinU s ω ≤ f (s : ℝ)} := fun k hk ↦ by
    ext x; simp only [vertexSet_initialPAGraph, mem_union, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _⟩ ↦ by omega⟩
  induction t with
  | zero => exact ⟨hbase 0 (by omega), by simp, by simp [cumDegree], connected_initialPAGraph,
      isLoopAt_initialPAGraph⟩
  | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs
    · exact ⟨hbase 1 le_rfl, by simp, by simp [cumDegree], connected_initialPAGraph,
        isLoopAt_initialPAGraph⟩
    · obtain ⟨hV, hE, hD, hConn, hLoop⟩ := ih
      have hs1 : 1 ≤ s := hs; rw [max_eq_right hs1] at hE hD; set G := paGraph f s ω
      have h1V : 1 ∈ V(G) := by rw [hV]; exact Or.inl rfl
      have hDpos : 0 < cumDegree G (s + 1) := by omega
      have he_notMem : s + 1 ∉ E(G) := by rw [hE]; simp
      have hE_fin : E(G).Finite := by rw [hE]; exact Finset.finite_toSet _
      have hs1_notMemV : s + 1 ∉ V(G) := by
        rw [hV]; simp only [mem_union, mem_singleton_iff, mem_ofPred_eq]; omega
      let u := sampleByDegree G s (attachW (s + 1) ω)
      let v := sampleByDegree G s (labelV (s + 1) ω)
      let w₂ := if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then s + 1 else v
      have huV : u ∈ V(G) := sampleByDegree_mem_vertexSet h1V hDpos _
      have hvV : v ∈ V(G) := sampleByDegree_mem_vertexSet h1V hDpos _
      have hIco : ∀ x, sampleByDegree G s x ∈ Finset.Ico 1 (s + 2) := fun x ↦ by
        have := sampleByDegree_mem_Icc hDpos x; rw [Finset.mem_Ico]; omega
      have hu_Ico : u ∈ Finset.Ico 1 (s + 2) := hIco _
      have hw₂_Ico : w₂ ∈ Finset.Ico 1 (s + 2) := by
        dsimp only [w₂]; split_ifs; exacts [Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hIco _]
      have hstep_eq : paGraph f (s + 1) ω = addLink G (s + 1) u w₂ := by
        rw [paGraph_succ f hs1 ω]; dsimp only [G, u, v, w₂]; split_ifs <;> rfl
      rw [hstep_eq, max_eq_right (by omega : 1 ≤ s + 1)]
      refine ⟨?_, ?_, ?_, connected_addLink hConn he_notMem huV w₂,
        hLoop.mono (le_addLink G (s + 1) u w₂)⟩
      · rw [vertexSet_addLink he_notMem]; dsimp only [w₂]; split_ifs with hcoin
        · rw [insert_comm, insert_eq_of_mem huV, hV]
          ext x; simp only [mem_insert_iff, mem_union, mem_singleton_iff, mem_ofPred_eq]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with rfl | rfl | ⟨h2, hle, hc⟩
            exacts [Or.inr ⟨by omega, le_rfl, hcoin⟩, Or.inl rfl, Or.inr ⟨h2, by omega, hc⟩]
          · rcases h with rfl | ⟨h2, hle, hc⟩
            exacts [Or.inr (Or.inl rfl), (eq_or_lt_of_le hle).elim (fun hx ↦ hx ▸ Or.inl rfl)
              fun _ ↦ Or.inr (Or.inr ⟨h2, by omega, hc⟩)]
        · rw [insert_eq_of_mem (mem_insert_of_mem v huV), insert_eq_of_mem hvV, hV]
          ext x; simp only [mem_union, mem_singleton_iff, mem_ofPred_eq]
          refine ⟨fun h ↦ h.imp_right fun ⟨h2, hle, hc⟩ ↦ ⟨h2, by omega, hc⟩,
            fun h ↦ h.imp_right fun ⟨h2, hle, hc⟩ ↦ ⟨h2, ?_, hc⟩⟩
          rcases eq_or_lt_of_le hle with rfl | hlt; exacts [(hcoin hc).elim, by omega]
      · rw [edgeSet_addLink he_notMem, hE]
        ext x; simp only [mem_insert_iff, Finset.mem_coe, Finset.mem_Icc]; omega
      · rw [cumDegree_def]; simp_rw [degree_addLink hE_fin he_notMem u w₂, Finset.sum_add_distrib]
        rw [Finset.sum_Ico_succ_top (by omega), ← cumDegree_def, hD,
          G.degree_eq_zero_of_notMem hs1_notMemV, add_zero, Finset.sum_ite_eq' _ u,
          Finset.sum_ite_eq' _ w₂]; simp [hu_Ico, hw₂_Ico]; omega
/-- Explicit description of the vertex set $V(G_t(f)(\omega))$. -/
theorem vertexSet_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    V(paGraph f t ω) = {1} ∪ {s : ℕ | 2 ≤ s ∧ s ≤ t ∧ coinU s ω ≤ f (s : ℝ)} := (paInv f t ω).1
/-- Every vertex of $G_t(f)(\omega)$ lies in $\{1, \dots, \max(1, t)\}$. -/
theorem vertexSet_paGraph_subset_Icc (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    V(paGraph f t ω) ⊆ ↑(Finset.Icc 1 (max 1 t)) := fun x hx ↦ by
  rw [vertexSet_paGraph] at hx; simp only [Finset.mem_coe, Finset.mem_Icc]
  rcases hx with rfl | ⟨_, _, _⟩ <;> omega
/-- Finiteness of $V(G_t(f)(\omega))$. -/
theorem finite_vertexSet_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : V(paGraph f t ω).Finite :=
  (Finset.finite_toSet _).subset (vertexSet_paGraph_subset_Icc f t ω)
/-- Explicit description of the edge set $E(G_t(f)(\omega)) = \{1, \dots, \max(1, t)\}$. -/
theorem edgeSet_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    E(paGraph f t ω) = ↑(Finset.Icc 1 (max 1 t)) := (paInv f t ω).2.1
/-- Finiteness of $E(G_t(f)(\omega))$. -/
theorem finite_edgeSet_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : E(paGraph f t ω).Finite :=
  edgeSet_paGraph f t ω ▸ Finset.finite_toSet _
/-- Total cumulative degree identity `cumDegree (paGraph f t ω) (max 1 t + 1) = 2 * max 1 t`. -/
theorem cumDegree_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    cumDegree (paGraph f t ω) (max 1 t + 1) = 2 * max 1 t := (paInv f t ω).2.2.1
/-- Sum of degrees over $\{1, \dots, \max(1, t)\}$ in $G_t(f)(\omega)$ equals $2 \max(1, t)$. -/
theorem sum_degree_Icc_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    ∑ v ∈ Finset.Icc 1 (max 1 t), (paGraph f t ω).degree v = 2 * max 1 t := by
  rw [show Finset.Icc 1 (max 1 t) = Finset.Ico 1 (max 1 t + 1) by
    ext v; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, ← cumDegree_def, cumDegree_paGraph]
/-- Every realization $G_t(f)(\omega)$ is connected. -/
theorem connected_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : (paGraph f t ω).Connected :=
  (paInv f t ω).2.2.2.1
/-- Edge `1` remains a self-loop at vertex `1` in $G_t(f)(\omega)$ for all $t$. -/
theorem isLoopAt_one_paGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : (paGraph f t ω).IsLoopAt 1 1 :=
  (paInv f t ω).2.2.2.2
/-- Subgraph monotonicity $G_s(f)(\omega) \le G_t(f)(\omega)$ for $s \le t$. -/
theorem paGraph_mono (f : ℝ → ℝ) {s t : ℕ} (hst : s ≤ t) (ω : PASample) :
    paGraph f s ω ≤ paGraph f t ω := by
  refine Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans ?_) t hst
  rcases k.eq_zero_or_pos with rfl | hk; · simp
  rw [paGraph_succ f hk ω]; dsimp only; split_ifs <;> exact le_addLink _ _ _ _
/-- `paGraph f t ω` depends only on the prefix `(ω 0, ..., ω t)`. -/
theorem paGraph_eq_of_prefix_eq (f : ℝ → ℝ) {t : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ t, ω₁ i = ω₂ i) : paGraph f t ω₁ = paGraph f t ω₂ := by
  induction t with | zero => rfl | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · rfl
    rw [paGraph_succ f hs, paGraph_succ f hs]; dsimp only
    rw [ih fun i hi ↦ h i (by omega), show coinU (s + 1) ω₁ = coinU (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 0, show attachW (s + 1) ω₁ = attachW (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 1, show labelV (s + 1) ω₁ = labelV (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 2]
private lemma measFinite_paGraph (f : ℝ → ℝ) (t : ℕ) : MeasFinite (paGraph f t) := by
  induction t with | zero => exact measFinite_const initialPAGraph | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · exact measFinite_const initialPAGraph
    rw [funext (paGraph_succ f hs)]; exact ih.bind fun G ↦
      (measFinite_sampleByDegree G s (measurable_attachW (s + 1))).bind fun u ↦
        (measFinite_sampleByDegree G s (measurable_labelV (s + 1))).bind fun v ↦
          MeasFinite.ite (fun ω ↦ coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)))
            (measurable_coinU (s + 1) measurableSet_Iic)
            (measFinite_const (addLink G (s + 1) u (s + 1)))
            (measFinite_const (addLink G (s + 1) u v))
/-- Finite range of `paGraph f t` on `PASample`. -/
theorem finite_range_paGraph (f : ℝ → ℝ) (t : ℕ) : (range (paGraph f t)).Finite :=
  (measFinite_paGraph f t).1
/-- `paGraph f t` is measurable on `PASample`. -/
theorem measurable_paGraph (f : ℝ → ℝ) (t : ℕ) : Measurable (paGraph f t) :=
  (measFinite_paGraph f t).measurable_top
/-- `paGraph f t` is measurable with respect to `paFiltration t`. -/
theorem measurable_paGraph_paFiltration (f : ℝ → ℝ) (t : ℕ) :
    Measurable[paFiltration t] (paGraph f t) :=
  measurable_paFiltration_of_prefix_eq (measurable_paGraph f t) fun _ _ h ↦
    paGraph_eq_of_prefix_eq f h
/-- Doubly-labeled Barabási--Albert random tree $\mathcal{T}_t$ on `PASample`. -/
@[expose] noncomputable def doublyLabeledTree : ℕ → PASample → Graph ℕ ℕ
  | 0, _ | 1, _ => initialPAGraph
  | s + 2, ω => addLink (doublyLabeledTree (s + 1) ω) (s + 2)
      (sampleByDegree (doublyLabeledTree (s + 1) ω) (s + 1) (attachW (s + 2) ω)) (s + 2)
@[simp] lemma doublyLabeledTree_zero (ω : PASample) :
    doublyLabeledTree 0 ω = initialPAGraph := by rfl
@[simp] lemma doublyLabeledTree_one (ω : PASample) :
    doublyLabeledTree 1 ω = initialPAGraph := by rfl
/-- Primary attachment parent $w(v_j)$ in the doubly-labeled tree $\mathcal{T}_t$. -/
@[expose] noncomputable def treeAttachParent : ℕ → PASample → ℕ
  | 0, _ | 1, _ => 1
  | s + 2, ω => sampleByDegree (doublyLabeledTree (s + 1) ω) (s + 1) (attachW (s + 2) ω)
/-- Secondary ghost-label vertex $\ell(v_j)$ in the doubly-labeled tree $\mathcal{T}_t$. -/
@[expose] noncomputable def treeGhostLabel : ℕ → PASample → ℕ
  | 0, _ | 1, _ => 1
  | s + 2, ω => sampleByDegree (doublyLabeledTree (s + 1) ω) (s + 1) (labelV (s + 2) ω)
/-- One-step recursion of `treeAttachParent (s + 1) ω` for `1 ≤ s`. -/
theorem treeAttachParent_succ {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    treeAttachParent (s + 1) ω = sampleByDegree (doublyLabeledTree s ω) s (attachW (s + 1) ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
/-- One-step recursion of `treeGhostLabel (s + 1) ω` for `1 ≤ s`. -/
theorem treeGhostLabel_succ {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    treeGhostLabel (s + 1) ω = sampleByDegree (doublyLabeledTree s ω) s (labelV (s + 1) ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
/-- One-step recursion of `doublyLabeledTree (s + 1) ω` for `1 ≤ s`. -/
theorem doublyLabeledTree_succ {s : ℕ} (hs : 1 ≤ s) (ω : PASample) : doublyLabeledTree (s + 1) ω =
    addLink (doublyLabeledTree s ω) (s + 1) (treeAttachParent (s + 1) ω) (s + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl
private lemma tree_eq_pa (t : ℕ) (ω : PASample) :
    doublyLabeledTree t ω = paGraph (fun _ ↦ 1) t (fun s i ↦ if i = 0 then 0 else ω s i) := by
  induction t with | zero => rfl | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · rfl
    rw [doublyLabeledTree_succ hs, treeAttachParent_succ hs, ih, paGraph_succ _ hs]
    simp [coinU, attachW]
/-- Vertex set $V(\mathcal{T}_t(\omega)) = \{1, \dots, \max(1, t)\}$. -/
theorem vertexSet_doublyLabeledTree (t : ℕ) (ω : PASample) :
    V(doublyLabeledTree t ω) = ↑(Finset.Icc 1 (max 1 t)) := by
  rw [tree_eq_pa, vertexSet_paGraph]; ext x
  simp only [coinU, ↓reduceIte, zero_le_one, and_true, mem_union, mem_singleton_iff,
    mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]; omega
/-- Edge set $E(\mathcal{T}_t(\omega)) = \{1, \dots, \max(1, t)\}$. -/
theorem edgeSet_doublyLabeledTree (t : ℕ) (ω : PASample) :
    E(doublyLabeledTree t ω) = ↑(Finset.Icc 1 (max 1 t)) := tree_eq_pa t ω ▸ edgeSet_paGraph _ t _
/-- Cumulative degree identity `cumDegree (doublyLabeledTree t ω) (max 1 t + 1) = 2 * max 1 t`. -/
theorem cumDegree_doublyLabeledTree (t : ℕ) (ω : PASample) :
    cumDegree (doublyLabeledTree t ω) (max 1 t + 1) = 2 * max 1 t :=
  tree_eq_pa t ω ▸ cumDegree_paGraph _ t _
/-- Every realization $\mathcal{T}_t(\omega)$ is connected. -/
theorem connected_doublyLabeledTree (t : ℕ) (ω : PASample) : (doublyLabeledTree t ω).Connected :=
  tree_eq_pa t ω ▸ connected_paGraph _ t _
/-- Edge `1` is a self-loop at vertex `1` in $\mathcal{T}_t(\omega)$. -/
theorem isLoopAt_one_doublyLabeledTree (t : ℕ) (ω : PASample) :
    (doublyLabeledTree t ω).IsLoopAt 1 1 := tree_eq_pa t ω ▸ isLoopAt_one_paGraph _ t _
private lemma cumDegree_tree_pos {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    0 < cumDegree (doublyLabeledTree s ω) (s + 1) := by
  have := cumDegree_doublyLabeledTree s ω; rw [max_eq_right hs] at this; omega
/-- Range bounds `1 ≤ treeAttachParent (s + 1) ω ≤ s` for `1 ≤ s`. -/
theorem treeAttachParent_bounds {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    1 ≤ treeAttachParent (s + 1) ω ∧ treeAttachParent (s + 1) ω ≤ s :=
  treeAttachParent_succ hs ω ▸ sampleByDegree_mem_Icc (cumDegree_tree_pos hs ω) _
/-- Range bounds `1 ≤ treeGhostLabel (s + 1) ω ≤ s` for `1 ≤ s`. -/
theorem treeGhostLabel_bounds {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    1 ≤ treeGhostLabel (s + 1) ω ∧ treeGhostLabel (s + 1) ω ≤ s :=
  treeGhostLabel_succ hs ω ▸ sampleByDegree_mem_Icc (cumDegree_tree_pos hs ω) _
private lemma treeGhostLabel_bounds_of_two_le {j : ℕ} (hj : 2 ≤ j) (ω : PASample) :
    1 ≤ treeGhostLabel j ω ∧ treeGhostLabel j ω ≤ j - 1 := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
    treeGhostLabel_bounds (s := j - 1) (by omega) ω
/-- Recursive vertex-collapsing representative map on $\mathbb{N}$. -/
noncomputable def collapseRep (f : ℝ → ℝ) (ω : PASample) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => if coinU (k + 2) ω ≤ f (((k + 2 : ℕ) : ℝ)) then k + 2 else
      have : treeGhostLabel (k + 2) ω < k + 2 :=
        Nat.lt_succ_of_le (treeGhostLabel_bounds (Nat.succ_pos k) ω).2
      collapseRep f ω (treeGhostLabel (k + 2) ω)
/-- For `j ≤ 1`, `collapseRep f ω j = j`. -/
theorem collapseRep_of_le_one (f : ℝ → ℝ) (ω : PASample) {j : ℕ} (hj : j ≤ 1) :
    collapseRep f ω j = j := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [collapseRep]
/-- For `2 ≤ j`, `collapseRep f ω j` keeps `j` if `coinU j ω ≤ f j` and follows `treeGhostLabel j`
otherwise. -/
theorem collapseRep_of_two_le (f : ℝ → ℝ) (ω : PASample) {j : ℕ} (hj : 2 ≤ j) :
    collapseRep f ω j =
      if coinU j ω ≤ f (j : ℝ) then j else collapseRep f ω (treeGhostLabel j ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [collapseRep]
/-- For `1 ≤ j`, `1 ≤ collapseRep f ω j ∧ collapseRep f ω j ≤ j`. -/
theorem collapseRep_bounds (f : ℝ → ℝ) (ω : PASample) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ collapseRep f ω j ∧ collapseRep f ω j ≤ j := by
  revert hj; refine Nat.strong_induction_on j fun j ih hj ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2; · obtain rfl : j = 1 := (by omega); simp [collapseRep]
  rw [collapseRep_of_two_le f ω hj2]; split_ifs; · exact ⟨by omega, le_rfl⟩
  obtain ⟨hg1, hgle⟩ := treeGhostLabel_bounds_of_two_le hj2 ω
  obtain ⟨h1, hle⟩ := ih (treeGhostLabel j ω) (by omega) hg1; exact ⟨h1, by omega⟩
/-- Collapsing tower compatibility: if `f s ≤ h s` for all `2 ≤ s ≤ j`, then collapsing along `h`
followed by `f` agrees with collapsing directly along `f`. -/
theorem collapseRep_collapseRep {f h : ℝ → ℝ} (ω : PASample) {j : ℕ}
    (hfh : ∀ s : ℕ, 2 ≤ s → s ≤ j → f (s : ℝ) ≤ h (s : ℝ)) :
    collapseRep f ω (collapseRep h ω j) = collapseRep f ω j := by
  revert hfh; refine Nat.strong_induction_on j fun j ih hfh ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2; · rw [collapseRep_of_le_one h ω (by omega)]
  rw [collapseRep_of_two_le h ω hj2, collapseRep_of_two_le f ω hj2]
  by_cases hcf : coinU j ω ≤ f (j : ℝ)
  · simp [hcf, hcf.trans (hfh j hj2 le_rfl), collapseRep_of_two_le f ω hj2]
  · simp only [hcf, ↓reduceIte]; split_ifs with hch
    · rw [collapseRep_of_two_le f ω hj2]; simp [hcf]
    · obtain ⟨_, hgle⟩ := treeGhostLabel_bounds_of_two_le hj2 ω
      exact ih _ (by omega) fun s hs2 hsl ↦ hfh s hs2 (by omega)
private noncomputable def treeAndRep (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : Graph ℕ ℕ × (ℕ → ℕ) :=
  (doublyLabeledTree t ω, fun k ↦ if k ≤ max 1 t then collapseRep f ω k else 0)
private lemma treeAndRep_zero (f : ℝ → ℝ) (ω : PASample) :
    treeAndRep f 0 ω = (initialPAGraph, fun k ↦ if k ≤ 1 then k else 0) :=
  Prod.ext rfl (funext fun k ↦ by
    dsimp only [treeAndRep]; rw [Nat.max_zero]
    by_cases hk : k ≤ 1; · simp [hk, collapseRep_of_le_one f ω hk]
    · simp [hk])
private lemma treeAndRep_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    treeAndRep f (s + 1) ω =
      let p := treeAndRep f s ω
      let u := sampleByDegree p.1 s (attachW (s + 1) ω)
      let v := sampleByDegree p.1 s (labelV (s + 1) ω)
      let c := if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then s + 1 else p.2 v
      (addLink p.1 (s + 1) u (s + 1), fun k ↦ if k = s + 1 then c else p.2 k) := by
  dsimp only [treeAndRep]; refine Prod.ext ?_ (funext fun k ↦ ?_)
  · rw [doublyLabeledTree_succ hs, treeAttachParent_succ hs]
  · rw [max_eq_right (by omega : 1 ≤ s + 1), max_eq_right hs]
    by_cases hk : k = s + 1
    · subst hk; simp only [le_rfl, ↓reduceIte]
      rw [collapseRep_of_two_le f ω (by omega), treeGhostLabel_succ hs]
      have hv := (treeGhostLabel_bounds hs ω).2; rw [treeGhostLabel_succ hs] at hv
      split_ifs <;> rfl
    · simp [hk, show (k ≤ s + 1) ↔ (k ≤ s) by omega]
private lemma treeAndRep_eq_of_prefix_eq (f : ℝ → ℝ) {t : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ t, ω₁ i = ω₂ i) : treeAndRep f t ω₁ = treeAndRep f t ω₂ := by
  induction t with
  | zero => rw [treeAndRep_zero, treeAndRep_zero]
  | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · exact ih fun i hi ↦ h i (by omega)
    rw [treeAndRep_succ f hs, treeAndRep_succ f hs]; dsimp only
    rw [ih fun i hi ↦ h i (by omega), show coinU (s + 1) ω₁ = coinU (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 0, show attachW (s + 1) ω₁ = attachW (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 1, show labelV (s + 1) ω₁ = labelV (s + 1) ω₂ from
      congrFun (h (s + 1) le_rfl) 2]
/-- `collapseRep f ω j` depends only on the prefix `(ω 0, ..., ω j)`. -/
theorem collapseRep_eq_of_prefix_eq (f : ℝ → ℝ) {j : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ j, ω₁ i = ω₂ i) : collapseRep f ω₁ j = collapseRep f ω₂ j := by
  rcases le_or_gt j 1 with hj1 | hj2
  · rw [collapseRep_of_le_one f ω₁ hj1, collapseRep_of_le_one f ω₂ hj1]
  · have heq := congrArg (fun p ↦ p.2 j)
      (treeAndRep_eq_of_prefix_eq f (t := j) (ω₁ := ω₁) (ω₂ := ω₂) h)
    simpa only [treeAndRep, max_eq_right (by omega : 1 ≤ j), le_rfl, ↓reduceIte] using heq
/-- Collapsed multigraph $f(\mathcal{T}_t)(\omega) =
\mathcal{T}_t(\omega).\mathrm{map}(\mathrm{collapseRep}_f(\omega))$. -/
@[expose] noncomputable def collapseGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : Graph ℕ ℕ :=
  (doublyLabeledTree t ω).map (collapseRep f ω)
@[simp] lemma collapseGraph_zero (f : ℝ → ℝ) (ω : PASample) :
    collapseGraph f 0 ω = initialPAGraph := by
  rw [collapseGraph, doublyLabeledTree_zero,
    Graph.map_eq_of_eqOn (g := id) fun v hv ↦ ?_, Graph.map_id]
  rw [vertexSet_initialPAGraph, mem_singleton_iff] at hv; subst hv; simp [collapseRep]
@[simp] lemma collapseGraph_one (f : ℝ → ℝ) (ω : PASample) :
    collapseGraph f 1 ω = initialPAGraph := collapseGraph_zero f ω
/-- Stepwise vertex/edge recursion of `collapseGraph f (s + 1) ω` for `1 ≤ s`. -/
theorem collapseGraph_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    collapseGraph f (s + 1) ω =
      if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then
        addLink (collapseGraph f s ω) (s + 1) (collapseRep f ω (treeAttachParent (s + 1) ω)) (s + 1)
      else addLink (collapseGraph f s ω) (s + 1) (collapseRep f ω (treeAttachParent (s + 1) ω))
        (collapseRep f ω (treeGhostLabel (s + 1) ω)) := by
  have he : s + 1 ∉ E(doublyLabeledTree s ω) := by
    rw [edgeSet_doublyLabeledTree, max_eq_right hs]; simp
  rw [collapseGraph, doublyLabeledTree_succ hs, map_addLink he, ← collapseGraph,
    collapseRep_of_two_le f ω (j := s + 1) (by omega)]; split_ifs <;> rfl
/-- Quotient compatibility of `collapseGraph`: if `f s ≤ h s` for `2 ≤ s ≤ t`, then
`collapseGraph f t ω = (collapseGraph h t ω).map (collapseRep f ω)`. -/
theorem collapseGraph_eq_map_collapseRep {f h : ℝ → ℝ} {t : ℕ} (ω : PASample)
    (hfh : ∀ s : ℕ, 2 ≤ s → s ≤ t → f (s : ℝ) ≤ h (s : ℝ)) :
    collapseGraph f t ω = (collapseGraph h t ω).map (collapseRep f ω) := by
  rw [collapseGraph, collapseGraph, Graph.map_map]
  refine (Graph.map_eq_of_eqOn fun v hv ↦ ?_).symm
  rw [vertexSet_doublyLabeledTree] at hv; simp only [Finset.mem_coe, Finset.mem_Icc] at hv
  rcases t.eq_zero_or_pos with rfl | ht; · obtain rfl : v = 1 := (by omega); simp [collapseRep]
  exact collapseRep_collapseRep ω fun s hs2 hsv ↦ hfh s hs2 (by omega)
private lemma collapseGraph_eq_treeAndRep (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    collapseGraph f t ω = (treeAndRep f t ω).1.map (treeAndRep f t ω).2 :=
  Graph.map_eq_of_eqOn fun v hv ↦ by
    rw [vertexSet_doublyLabeledTree] at hv; simp only [Finset.mem_coe, Finset.mem_Icc] at hv
    dsimp only [treeAndRep]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hv.2 h).symm
/-- `collapseGraph f t ω` depends only on the prefix `(ω 0, ..., ω t)`. -/
theorem collapseGraph_eq_of_prefix_eq (f : ℝ → ℝ) {t : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ t, ω₁ i = ω₂ i) : collapseGraph f t ω₁ = collapseGraph f t ω₂ := by
  rw [collapseGraph_eq_treeAndRep, collapseGraph_eq_treeAndRep, treeAndRep_eq_of_prefix_eq f h]
private lemma measFinite_treeAndRep (f : ℝ → ℝ) (t : ℕ) : MeasFinite (treeAndRep f t) := by
  induction t with
  | zero => rw [funext (treeAndRep_zero f)]; exact measFinite_const _
  | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · exact ih
    rw [funext (treeAndRep_succ f hs)]; exact ih.bind fun p ↦
      (measFinite_sampleByDegree p.1 s (measurable_attachW (s + 1))).bind fun u ↦
        (measFinite_sampleByDegree p.1 s (measurable_labelV (s + 1))).bind fun v ↦
          (MeasFinite.ite (fun ω ↦ coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)))
            (measurable_coinU (s + 1) measurableSet_Iic)
            (measFinite_const (s + 1)) (measFinite_const (p.2 v))).bind fun c ↦
              measFinite_const (addLink p.1 (s + 1) u (s + 1),
                fun k ↦ if k = s + 1 then c else p.2 k)
/-- `collapseGraph f t` is measurable on `PASample`. -/
theorem measurable_collapseGraph (f : ℝ → ℝ) (t : ℕ) : Measurable (collapseGraph f t) := by
  rw [funext (collapseGraph_eq_treeAndRep f t)]
  exact ((measFinite_treeAndRep f t).bind fun p ↦ measFinite_const (p.1.map p.2)).measurable_top
/-- `collapseGraph f t` is measurable with respect to `paFiltration t`. -/
theorem measurable_collapseGraph_paFiltration (f : ℝ → ℝ) (t : ℕ) :
    Measurable[paFiltration t] (collapseGraph f t) :=
  measurable_paFiltration_of_prefix_eq (measurable_collapseGraph f t) fun _ _ h ↦
    collapseGraph_eq_of_prefix_eq f h

private lemma isProb_paMap {α : Type*} [MeasurableSpace α] {F : PASample → α} (hF : Measurable F) :
    IsProbabilityMeasure (paMeasure.map F) :=
  (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
/-- Marginal distribution of $G_t(f)$ under `paMeasure`. -/
@[expose] noncomputable def paGraphLaw (f : ℝ → ℝ) (t : ℕ) : Measure (Graph ℕ ℕ) :=
  paMeasure.map (paGraph f t)
/-- `paGraphLaw f t` is a probability measure. -/
instance instIsProbabilityMeasurePaGraphLaw (f : ℝ → ℝ) (t : ℕ) :
    IsProbabilityMeasure (paGraphLaw f t) := isProb_paMap (measurable_paGraph f t)
/-- Marginal distribution of $f(\mathcal{T}_t)$ under `paMeasure`. -/
@[expose] noncomputable def collapseGraphLaw (f : ℝ → ℝ) (t : ℕ) : Measure (Graph ℕ ℕ) :=
  paMeasure.map (collapseGraph f t)
/-- `collapseGraphLaw f t` is a probability measure. -/
instance instIsProbabilityMeasureCollapseGraphLaw (f : ℝ → ℝ) (t : ℕ) :
    IsProbabilityMeasure (collapseGraphLaw f t) := isProb_paMap (measurable_collapseGraph f t)
/-- Full trajectory distribution of $(G_t(f))_{t \in \mathbb{N}}$ under `paMeasure`. -/
@[expose] noncomputable def paProcessLaw (f : ℝ → ℝ) : Measure (ℕ → Graph ℕ ℕ) :=
  paMeasure.map fun ω t ↦ paGraph f t ω
/-- `paProcessLaw f` is a probability measure. -/
instance instIsProbabilityMeasurePaProcessLaw (f : ℝ → ℝ) :
    IsProbabilityMeasure (paProcessLaw f) :=
  isProb_paMap (measurable_pi_iff.mpr (measurable_paGraph f))
/-- Full trajectory distribution of $(f(\mathcal{T}_t))_{t \in \mathbb{N}}$ under `paMeasure`. -/
@[expose] noncomputable def collapseProcessLaw (f : ℝ → ℝ) : Measure (ℕ → Graph ℕ ℕ) :=
  paMeasure.map fun ω t ↦ collapseGraph f t ω
/-- `collapseProcessLaw f` is a probability measure. -/
instance instIsProbabilityMeasureCollapseProcessLaw (f : ℝ → ℝ) :
    IsProbabilityMeasure (collapseProcessLaw f) :=
  isProb_paMap (measurable_pi_iff.mpr (measurable_collapseGraph f))

end Papers.arxiv_2307_03732
