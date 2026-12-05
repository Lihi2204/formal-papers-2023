module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.CographConvergence
public import Papers.arxiv_2306_04278.CographCoupling
public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.ExpectedDensities

/-!
# Cographon Laws and Expected Induced Densities for `W^{rec}_p`

This module formalizes Proposition 1.14 (`prop:expected_densities_Wrec`) and defines the law
measures `recCographonLawMeas` and `brownianCographonLawMeas` from Section 1.4 of Valentin Féray
and Kelvin Rivera-Lopez, *The permuton limit of random recursive separable permutations*
(`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».unlabeledGraphDensity`,
  `Papers.«arxiv-2306.04278».expected_unlabeledGraphDensity_recGraphon`:
  Proposition 1.14 computing
  `E[dens(H, W^{rec}_p)] = P(G^{(n),p} ≃ H) = N_{inc}(H) / (n - 1)! * p^{Z(H)} *`
  `(1 - p)^{n - 1 - Z(H)}`.
* `Papers.«arxiv-2306.04278».recCographonLawMeas`,
  `Papers.«arxiv-2306.04278».brownianCographonLawMeas`:
  probability distributions of `W^{rec}_p` and `W^{Br}_p` on `GraphonSpaceI`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Induced Graph Densities and Sampling Bridge -/

/-- The **induced unlabeled graph density** `dens(H, W)` of `H : SimpleGraph (Fin n)` in
`W : GraphonSpaceI`, summing `indHomDensityOnSpace G W` over all labeled graphs `G` on `Fin n`
isomorphic to `H`. -/
def unlabeledGraphDensity {n : ℕ} (H : SimpleGraph (Fin n))
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : ℝ := by
  classical
  exact ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ Nonempty (G ≃g H)),
    TauCeti.DenseGraphLimits.indHomDensityOnSpace G W

theorem unlabeledGraphDensity_def {n : ℕ} (H : SimpleGraph (Fin n))
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    unlabeledGraphDensity H W = by
      classical
      exact ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun G ↦ Nonempty (G ≃g H)),
        TauCeti.DenseGraphLimits.indHomDensityOnSpace G W := by
  rfl

theorem unlabeledGraphDensity_eq_sum_ite {n : ℕ} (H : SimpleGraph (Fin n))
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) :
    unlabeledGraphDensity H W = by
      classical
      exact ∑ G : SimpleGraph (Fin n),
        (if Nonempty (G ≃g H) then (1 : ℝ) else 0) *
          TauCeti.DenseGraphLimits.indHomDensityOnSpace G W := by
  classical
  dsimp only [unlabeledGraphDensity]; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ ↦ by split_ifs <;> simp

theorem unlabeledGraphDensity_nonneg {n : ℕ} (H : SimpleGraph (Fin n))
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : 0 ≤ unlabeledGraphDensity H W := by
  classical
  rw [unlabeledGraphDensity_def]
  exact Finset.sum_nonneg fun G _ ↦ TauCeti.DenseGraphLimits.indHomDensityOnSpace_nonneg G W

theorem unlabeledGraphDensity_le_one {n : ℕ} (H : SimpleGraph (Fin n))
    (W : TauCeti.DenseGraphLimits.GraphonSpaceI) : unlabeledGraphDensity H W ≤ 1 := by
  classical
  rw [unlabeledGraphDensity_def]
  exact (Finset.sum_le_univ_sum_of_nonneg fun G ↦
      TauCeti.DenseGraphLimits.indHomDensityOnSpace_nonneg G W).trans_eq
    (TauCeti.DenseGraphLimits.sum_indHomDensityOnSpace_eq_one W)

theorem continuous_unlabeledGraphDensity {n : ℕ} (H : SimpleGraph (Fin n)) :
    Continuous (unlabeledGraphDensity H) := by
  classical
  rw [show unlabeledGraphDensity H = fun W ↦ ∑ G ∈
      (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G ↦ Nonempty (G ≃g H)),
        TauCeti.DenseGraphLimits.indHomDensityOnSpace G W from
    funext fun W ↦ unlabeledGraphDensity_def H W]
  exact continuous_finsetSum _ fun G _ ↦ TauCeti.DenseGraphLimits.continuous_indHomDensityOnSpace G

/-- Finite sampled graph from `recRel u s` on `Fin n` evaluated at `x : Fin n → I`. -/
def sampledRecGraph (u : ℕ → ℝ) (s : ℕ → Bool) {n : ℕ} (x : Fin n → I) :
    SimpleGraph (Fin n) where
  Adj i j := (x i < x j ∧ recRel u s (x j : ℝ) (x i : ℝ)) ∨
    (x j < x i ∧ recRel u s (x i : ℝ) (x j : ℝ))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

theorem sampledRecGraph_adj (u : ℕ → ℝ) (s : ℕ → Bool) {n : ℕ} (x : Fin n → I) (i j : Fin n) :
    (sampledRecGraph u s x).Adj i j ↔
      (x i < x j ∧ recRel u s (x j : ℝ) (x i : ℝ)) ∨
        (x j < x i ∧ recRel u s (x i : ℝ) (x j : ℝ)) := by
  rfl

theorem indHomIntegrand_recGraphon {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableEq (SimpleGraph (Fin n))] (u : ℕ → ℝ) (s : ℕ → Bool) (x : Fin n → I) :
    TauCeti.DenseGraphLimits.indHomIntegrand H (recGraphon u s) x =
      if H = sampledRecGraph u s x then 1 else 0 := by
  classical
  rw [TauCeti.DenseGraphLimits.indHomIntegrand_eq_prod_edgeFinset_top]
  by_cases hH : H = sampledRecGraph u s x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hH h]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j =>
      rw [TauCeti.DenseGraphLimits.edgeFactor_mk, recGraphon_apply]
      have hadj : s(i, j) ∈ H.edgeFinset ↔ (sampledRecGraph u s x).Adj i j := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hH]
      dsimp only [sampledRecGraph] at hadj ⊢; split_ifs <;> simp_all
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hH]
    obtain ⟨i, j, hdiff⟩ : ∃ i j : Fin n, H.Adj i j ≠ (sampledRecGraph u s x).Adj i j := by
      by_contra hall; push Not at hall
      exact hH (SimpleGraph.ext (funext fun i ↦ funext fun j ↦ propext (iff_of_eq (hall i j))))
    have hij : i ≠ j := fun heq ↦ by subst heq; simp [SimpleGraph.irrefl] at hdiff
    refine Finset.prod_eq_zero (i := s(i, j)) (by simp [hij]) ?_
    rw [TauCeti.DenseGraphLimits.edgeFactor_mk, recGraphon_apply]
    have hadj : s(i, j) ∈ H.edgeFinset ↔ H.Adj i j := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp only [sampledRecGraph] at hdiff; split_ifs <;> simp_all

theorem sum_mul_indHomDensityOnSpace_recGraphonClass {n : ℕ}
    (f : SimpleGraph (Fin n) → ℝ) (u : ℕ → ℝ) (s : ℕ → Bool) :
    (∑ H : SimpleGraph (Fin n), f H *
      TauCeti.DenseGraphLimits.indHomDensityOnSpace H (recGraphonClass u s)) =
      ∫ x : Fin n → I, f (sampledRecGraph u s x)
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) := by
  classical
  simp_rw [recGraphonClass_def, TauCeti.DenseGraphLimits.indHomDensityOnSpace_mk,
    TauCeti.DenseGraphLimits.indHomDensity_def, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun H _ ↦
    (TauCeti.DenseGraphLimits.integrable_indHomIntegrand H (recGraphon u s)).const_mul (f H)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [indHomIntegrand_recGraphon]
  rw [Finset.sum_eq_single (sampledRecGraph u s x) (fun H _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

theorem ae_sampledRecGraph_iso_inducedPatternPerm {u : ℕ → ℝ} {s : ℕ → Bool}
    (hR : IsAEContinuumTotalOrder (recRel u s)) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x : Fin n → I ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)),
      let φ := recPhi u s
      Function.Injective (fun i ↦ (x i : ℝ)) ∧ Function.Injective (fun i ↦ φ (x i : ℝ)) ∧
      Nonempty ((inducedPatternPerm hn fun i ↦ ((x i : ℝ), φ (x i : ℝ))).inversionGraph ≃g
        sampledRecGraph u s x) := by
  let φ := recPhi u s
  have hφ_eq : recPhi u s = orderLevelFun (recRel u s) := funext (recPhi_def u s)
  have hφ : Measurable φ := by
    dsimp only [φ]; rw [hφ_eq]; exact measurable_orderLevelFun hR.measurableSet
  have hmapφ : unitUniformMeasure.map φ = unitUniformMeasure := by
    dsimp only [φ]; rw [hφ_eq]; exact map_orderLevelFun_eq_unitUniformMeasure hR
  have hne_u : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure), q.1 ≠ q.2 :=
    hR.ae_total_asym.mono fun q hq heq ↦ by
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact recRel_irrefl u s q.1 (heq ▸ h)
  have hne_φ : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure), φ q.1 ≠ φ q.2 :=
    (MeasurePreserving.prod ⟨hφ, hmapφ⟩ ⟨hφ, hmapφ⟩).quasiMeasurePreserving.ae hne_u
  let P : ℝ → ℝ → Prop := fun a b ↦ a ≠ b ∧ φ a ≠ φ b ∧ (recRel u s a b ↔ φ a < φ b)
  have hrelφ : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure),
      recRel u s q.1 q.2 ↔ φ q.1 < φ q.2 := by
    dsimp only [φ]; rw [hφ_eq]; exact ae_rel_iff_orderLevelFun_lt hR
  have hP : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure), P q.1 q.2 :=
    hne_u.and (hne_φ.and hrelφ)
  filter_upwards [(measurePreserving_pi_coe n).quasiMeasurePreserving.ae
      (ae_pi_pair_of_ae_prod n hP)] with x hpair
  have hx_inj : Function.Injective (fun i ↦ (x i : ℝ)) := fun i j h ↦
    by_contra fun hij ↦ (hpair i j hij).1 h
  have hφ_inj : Function.Injective (fun i ↦ φ (x i : ℝ)) := fun i j h ↦
    by_contra fun hij ↦ (hpair i j hij).2.1 h
  let π := inducedPatternPerm hn (fun i ↦ ((x i : ℝ), φ (x i : ℝ)))
  have hsz : π.size = n := size_inducedPatternPerm hn _
  obtain ⟨τ, hmono_y, hord⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hn
    ((isDistinctCoords_def _).mpr ⟨hx_inj, hφ_inj⟩) hsz).mp rfl
  have hmono_x : StrictMono (x ∘ τ) := fun a b hab ↦ Subtype.coe_lt_coe.mp (hmono_y hab)
  refine ⟨hx_inj, hφ_inj, ⟨{ toEquiv := (finCongr hsz).trans τ, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
  rw [PatternPerm.inversionGraph_adj]; dsimp only [sampledRecGraph]
  let a' : Fin n := a.cast hsz; let b' : Fin n := b.cast hsz
  change (x (τ a') < x (τ b') ∧ recRel u s (x (τ b') : ℝ) (x (τ a') : ℝ)) ∨
    (x (τ b') < x (τ a') ∧ recRel u s (x (τ a') : ℝ) (x (τ b') : ℝ)) ↔
    a < b ∧ π.perm b < π.perm a ∨ b < a ∧ π.perm a < π.perm b
  by_cases hab : a' = b'
  · rw [hab]; simp [show a = b from Fin.ext (by simpa [a', b'] using congrArg Fin.val hab)]
  · have hne_τ : τ a' ≠ τ b' := τ.injective.ne hab
    have h1 := (hord b' a').trans (hpair (τ b') (τ a') hne_τ.symm).2.2.symm
    have h2 := (hord a' b').trans (hpair (τ a') (τ b') hne_τ).2.2.symm
    dsimp only at h1 h2
    rw [congrArg π.perm (Fin.ext rfl : a'.cast hsz.symm = a),
      congrArg π.perm (Fin.ext rfl : b'.cast hsz.symm = b)] at h1 h2
    have hlt1 : x (τ a') < x (τ b') ↔ a < b :=
      (hmono_x.lt_iff_lt (a := a') (b := b')).trans
        (by simp only [a', b', Fin.lt_def, Fin.val_cast])
    have hlt2 : x (τ b') < x (τ a') ↔ b < a :=
      (hmono_x.lt_iff_lt (a := b') (b := a')).trans
        (by simp only [a', b', Fin.lt_def, Fin.val_cast])
    rw [← h1, ← h2, hlt1, hlt2]

theorem integral_sampledRec_eq_sampledPermLaw {u : ℕ → ℝ} {s : ℕ → Bool}
    (hR : IsAEContinuumTotalOrder (recRel u s)) {n : ℕ} (hn : 0 < n) (f : PatternPerm → ℝ) :
    ∫ x : Fin n → I, f (inducedPatternPerm hn fun i ↦ ((x i : ℝ), recPhi u s (x i : ℝ)))
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) =
      ∫ π, f π ∂((recPermuton u s).sampledPermLaw n hn) := by
  have hφ : Measurable (recPhi u s) := by
    rw [show recPhi u s = orderLevelFun (recRel u s) from funext (recPhi_def u s)]
    exact measurable_orderLevelFun hR.measurableSet
  have htu : Measurable (fun y : Fin n → ℝ ↦ fun i ↦ (y i, recPhi u s (y i))) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
      (hφ.comp (measurable_pi_apply i))
  have hlaw : (recPermuton u s).sampledPermLaw n hn =
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).map (inducedPatternPerm hn ∘
        fun y i ↦ (y i, recPhi u s (y i))) := by
    rw [Permuton.sampledPermLaw_def, toMeasure_recPermuton_of_isAEContinuumTotalOrder hR]
    simp_rw [graphMeasure_def]
    rw [← (Measure.pi_map_pi (μ := fun _ : Fin n ↦ unitUniformMeasure)
        fun _ ↦ ((measurable_id' : Measurable fun x : ℝ ↦ x).prodMk hφ).aemeasurable),
      Measure.map_map (measurable_inducedPatternPerm hn) htu]
  have hf_m : Measurable f := Measurable.of_discrete
  rw [hlaw, integral_map ((measurable_inducedPatternPerm hn).comp htu).aemeasurable
      hf_m.aestronglyMeasurable,
    ← (measurePreserving_pi_coe n).map_eq]
  exact (integral_map (measurePreserving_pi_coe n).measurable.aemeasurable
    (hf_m.comp ((measurable_inducedPatternPerm hn).comp htu)).aestronglyMeasurable).symm

/-! ### 2. Proposition 1.14 (`prop:expected_densities_Wrec`): Expected Graph Densities -/

/-- **Proposition 1.14 (`prop:expected_densities_Wrec`)**: for every `n > 0` and finite simple graph
`H : SimpleGraph (Fin n)`, `E[dens(H, W^{rec}_p)]` equals `P(G^{(n),p} ≃ H)` and
`N_{inc}(H) / (n - 1)! * p^{Z(H)} * (1 - p)^{n - 1 - Z(H)}`. -/
theorem expected_unlabeledGraphDensity_recGraphon (p : unitInterval) {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n)) :
    (∫ ω, unlabeledGraphDensity H (recGraphonClass ω.1 ω.2) ∂(recProbMeasure p) =
      ((recMarkovMeasure p).map (fun c ↦ recCograph c n)).real {G | Nonempty (G ≃g H)}) ∧
    (∫ ω, unlabeledGraphDensity H (recGraphonClass ω.1 ω.2) ∂(recProbMeasure p) =
      (H.incCotreeCount : ℝ) / ((n - 1).factorial : ℝ) *
        (p : ℝ) ^ H.cographZeroCount * (1 - (p : ℝ)) ^ (n - 1 - H.cographZeroCount)) := by
  classical
  let F : Finset PatternPerm :=
    (PatternPerm.permsOfSize n).filter fun π ↦ Nonempty (π.inversionGraph ≃g H)
  have hae : (fun ω : ΩSeq ↦ unlabeledGraphDensity H (recGraphonClass ω.1 ω.2)) =ᵐ[recProbMeasure p]
      fun ω ↦ ∑ π ∈ F, (recPermuton ω.1 ω.2).patternDensity π := by
    filter_upwards [ae_isAEContinuumTotalOrder_recRel p] with ω hR
    rw [unlabeledGraphDensity_eq_sum_ite, sum_mul_indHomDensityOnSpace_recGraphonClass]
    have hcongr : ∫ x : Fin n → I, (if Nonempty (sampledRecGraph ω.1 ω.2 x ≃g H) then (1 : ℝ)
          else 0) ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) =
        ∫ x : Fin n → I, (if Nonempty ((inducedPatternPerm hn fun i ↦
            ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))).inversionGraph ≃g H) then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure I)) := by
      refine integral_congr_ae ((ae_sampledRecGraph_iso_inducedPatternPerm hR hn).mono ?_)
      rintro x ⟨_, _, ⟨e⟩⟩
      have hiff : Nonempty (sampledRecGraph ω.1 ω.2 x ≃g H) ↔
          Nonempty ((inducedPatternPerm hn fun i ↦
            ((x i : ℝ), recPhi ω.1 ω.2 (x i : ℝ))).inversionGraph ≃g H) :=
        ⟨fun ⟨f⟩ ↦ ⟨e.trans f⟩, fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩⟩
      simp_rw [hiff]
    rw [hcongr, integral_sampledRec_eq_sampledPermLaw hR hn
        (fun π : PatternPerm ↦ if Nonempty (π.inversionGraph ≃g H) then (1 : ℝ) else 0),
      (recPermuton ω.1 ω.2).integral_sampledPermLaw hn, Finset.sum_filter]
    exact Finset.sum_congr rfl fun π _ ↦ by
      simp only [smul_eq_mul]; split_ifs <;> simp
  have hint : ∀ π : PatternPerm,
      Integrable (fun ω : ΩSeq ↦ (recPermuton ω.1 ω.2).patternDensity π) (recProbMeasure p) :=
    fun π ↦ Integrable.of_bound
      ((Permuton.measurable_patternDensity π).comp measurable_recPermuton).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        have hm := (recPermuton ω.1 ω.2).patternDensity_mem_Icc π
        rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  have hsum_int : ∫ ω, unlabeledGraphDensity H (recGraphonClass ω.1 ω.2) ∂(recProbMeasure p) =
      ∑ π ∈ F, ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) :=
    (integral_congr_ae hae).trans (integral_finsetSum F fun π _ ↦ hint π)
  refine ⟨?_, ?_⟩
  · have hterm : ∀ π ∈ F, ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
        ((recMarkovMeasure p).map (fun c ↦ recSepPerm c n)).real {π} := fun π hπ ↦ by
      have hsz : π.size = n := PatternPerm.mem_permsOfSize.mp (Finset.mem_filter.mp hπ).1
      rw [(expected_patternDensity_recPermuton p π).1, hsz]
    rw [hsum_int, Finset.sum_congr rfl hterm, sum_measureReal_singleton]
    have hpre1 : (fun c : ΩMarkov ↦ recSepPerm c n) ⁻¹' (F : Set PatternPerm) =
        {c : ΩMarkov | Nonempty ((recSepPerm c n).inversionGraph ≃g H)} := by
      ext c; simp [F, PatternPerm.mem_permsOfSize, size_recSepPerm c hn]
    have hpre2 : toPermCographMarkov ⁻¹' {c : ΩMarkov |
          Nonempty ((recSepPerm c n).inversionGraph ≃g H)} =
        {c : ΩMarkov | Nonempty ((recCograph c n) ≃g H)} := by
      ext c; have e := recPermCographIso_of_pos c hn
      exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
    have hm_set : MeasurableSet
        {c : ΩMarkov | Nonempty ((recSepPerm c n).inversionGraph ≃g H)} := by
      rw [← hpre1]; exact (MeasurableSet.of_discrete).preimage (measurable_recSepPerm n)
    conv_lhs =>
      rw [map_measureReal_apply (measurable_recSepPerm n) MeasurableSet.of_discrete, hpre1,
        ← map_toPermCographMarkov_recMarkovMeasure p,
        map_measureReal_apply measurable_toPermCographMarkov hm_set, hpre2]
    rw [map_measureReal_apply (measurable_recCograph n) MeasurableSet.of_discrete]; rfl
  · have hterm : ∀ π ∈ F, ∫ ω, (recPermuton ω.1 ω.2).patternDensity π ∂(recProbMeasure p) =
        (π.incBinTreeCount : ℝ) / ((n - 1).factorial : ℝ) *
          (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - 1 - π.des) := fun π hπ ↦ by
      have hsz : π.size = n := PatternPerm.mem_permsOfSize.mp (Finset.mem_filter.mp hπ).1
      rw [(expected_patternDensity_recPermuton p π).2, hsz]
    rw [hsum_int, Finset.sum_congr rfl hterm]
    by_cases hH : H.IsCograph
    · have hterm' : ∀ π ∈ F, (π.incBinTreeCount : ℝ) / ((n - 1).factorial : ℝ) *
          (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - 1 - π.des) =
          (π.incBinTreeCount : ℝ) * (((n - 1).factorial : ℝ)⁻¹ *
            (p : ℝ) ^ H.cographZeroCount * (1 - (p : ℝ)) ^ (n - 1 - H.cographZeroCount)) :=
          fun π hπ ↦ by
        obtain ⟨hmem, hiso⟩ := Finset.mem_filter.mp hπ
        have hsz : π.size = n := PatternPerm.mem_permsOfSize.mp hmem
        have hz := SimpleGraph.cographZeroCount_eq_sub_des hH hiso
        have hle := π.des_le_pred
        rw [show n - 1 - π.des = H.cographZeroCount by omega,
          show π.des = n - 1 - H.cographZeroCount by omega, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hterm', ← Finset.sum_mul, ← Nat.cast_sum,
        SimpleGraph.sum_incBinTreeCount_inversionGraph_iso hn H, div_eq_mul_inv]; ring
    · have hcot0 : H.incCotreeCount = 0 :=
        Nat.eq_zero_of_not_pos ((SimpleGraph.incCotreeCount_pos_iff_isCograph hn H).not.mpr hH)
      have hsum0 : ∑ π ∈ F, (π.incBinTreeCount : ℝ) / ((n - 1).factorial : ℝ) *
          (1 - (p : ℝ)) ^ π.des * (p : ℝ) ^ (n - 1 - π.des) = 0 :=
        Finset.sum_eq_zero fun π hπ ↦ by
          obtain ⟨_, ⟨e⟩⟩ := Finset.mem_filter.mp hπ
          have hns : ¬ π.IsSeparablePerm := fun hs ↦
            hH (e.isCograph_iff.mp
              ((PatternPerm.isCograph_inversionGraph_iff_isSeparablePerm π).mpr hs))
          have hcnt : π.incBinTreeCount = 0 :=
            Nat.eq_zero_of_not_pos
              ((PatternPerm.incBinTreeCount_pos_iff_isSeparablePerm π).not.mpr hns)
          simp [hcnt]
      rw [hsum0, hcot0]; simp

/-! ### 3. Cographon Law Measures on `GraphonSpaceI` -/

/-- Distribution of the recursive cographon `W^{rec}_p` on `GraphonSpaceI`. -/
def recCographonLawMeas (p : unitInterval) : Measure TauCeti.DenseGraphLimits.GraphonSpaceI :=
  (recProbMeasure p).map fun ω ↦ recGraphonClass ω.1 ω.2

theorem recCographonLawMeas_def (p : unitInterval) :
    recCographonLawMeas p = (recProbMeasure p).map fun ω ↦ recGraphonClass ω.1 ω.2 := by
  rfl

instance instIsProbabilityMeasureRecCographonLawMeas (p : unitInterval) :
    IsProbabilityMeasure (recCographonLawMeas p) := by
  rw [recCographonLawMeas_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_recGraphonClass.aemeasurable).mpr
    inferInstance

/-- Distribution of the biased Brownian cographon `W^{Br}_p` on `GraphonSpaceI`. -/
def brownianCographonLawMeas (p : unitInterval) :
    Measure TauCeti.DenseGraphLimits.GraphonSpaceI :=
  (brownianSeparableProductMeasure p).map fun ω ↦ brownianSeparableGraphonClass ω.1 ω.2

theorem brownianCographonLawMeas_def (p : unitInterval) :
    brownianCographonLawMeas p =
      (brownianSeparableProductMeasure p).map fun ω ↦ brownianSeparableGraphonClass ω.1 ω.2 := by
  rfl

instance instIsProbabilityMeasureBrownianCographonLawMeas (p : unitInterval) :
    IsProbabilityMeasure (brownianCographonLawMeas p) := by
  rw [brownianCographonLawMeas_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_brownianSeparableGraphonClass.aemeasurable).mpr inferInstance

end Papers.arxiv_2306_04278
