module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2307_06054.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random-Walk Transit Probabilities, Degree-Square Formula, and Asymptotic Transit Sets

Genuine `PMF` construction of $t$-step simple random walks on finite simple graphs starting
uniformly in a vertex subset, $1$-step edge-boundary symmetry for balanced colourings, the
$2$-step sum-of-squares formula, asymptotic transit sets $\mathcal{P}_t(\mathcal{G})$ and
$\mathcal{P}(\mathcal{G})$, and cycle-graph benchmark witnesses, proved under standard Lean axioms.

## Main declarations

* **Genuine `PMF` random walk and $t$-step stay probabilities**: `uniformFinsetPMF`,
  `randomWalkPMF`, `randomWalkPMF_apply`, `randomWalkPMF_toReal_apply`, `stayWalkFinset`,
  `stayProb`, `stayProbPair`, `stayProb_map_iso`, `stayProbPair_map_iso`.
* **One-step and two-step formulas**: `stayProb_eq_card_stayWalkFinset`, `stayProb_one`,
  `stayProb_one_eq_of_isBalancedColoring`, `card_stayWalkFinset_two`, `stayProb_two_eq_sum_sq_div`,
  `stayProb_two_eq_sum_sq`, `stayProb_two_eq_sum_degreeClass`.
* **Asymptotic transit sets**: `asymptoticStepTransitSet`, `asymptoticTransitSet`,
  `isClosed_asymptoticStepTransitSet`, `isClosed_asymptoticTransitSet`,
  `asymptoticTransitSet_subset_of_forall`, `swap_mem_asymptoticTransitSet_iff`.
* **Cycle benchmarks**: `stayProbPair_cycleGraph_four_consecutive`,
  `stayProbPair_cycleGraph_four_alternating`, `stayProbPair_cycleGraph_eight_asymmetric`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 1 (lines 64--77): `randomWalkPMF`, `stayProb`, `stayProbPair`, `stayProb_one`,
  `stayProb_one_eq_of_isBalancedColoring`.
* Section 2, `\label{squares}` (lines 126--142): `card_stayWalkFinset_two`,
  `stayProb_two_eq_sum_sq`, `stayProb_two_eq_sum_degreeClass`.
* Section 5 & Section 6 (lines 235--237, 577--587): `asymptoticStepTransitSet`,
  `asymptoticTransitSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph
open scoped Finset BigOperators ENNReal

/-! ### 1. Uniform Finite `PMF` and Simple Random Walk Trajectories -/

section RandomWalkPMF

/-- Uniform probability mass function on a nonempty `Finset`, assigning mass `(#S)⁻¹` to every
member of `S` and `0` outside `S`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset (fun a ↦ if a ∈ S then (#S : ℝ≥0∞)⁻¹ else 0) S
    (by rw [Finset.sum_congr rfl fun _ ha ↦ ite_eq_left ha, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
          (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right ha)

lemma uniformFinsetPMF_def {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    uniformFinsetPMF S hS = PMF.ofFinset (fun a ↦ if a ∈ S then (#S : ℝ≥0∞)⁻¹ else 0) S
      (by rw [Finset.sum_congr rfl fun _ ha ↦ ite_eq_left ha, Finset.sum_const, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
            (ENNReal.natCast_ne_top _))
      (fun _ ha ↦ ite_eq_right ha) := by rfl

@[simp, grind =] lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) (a : α) :
    uniformFinsetPMF S hS a = if a ∈ S then (#S : ℝ≥0∞)⁻¹ else 0 := by rfl

private lemma eq_snoc_iff {α : Type*} {t : ℕ} {w : Fin (t + 2) → α} {w' : Fin (t + 1) → α}
    {v : α} : w = Fin.snoc w' v ↔ w' = Fin.init w ∧ v = w (Fin.last (t + 1)) :=
  ⟨fun h ↦ h ▸ ⟨by simp, by simp⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (Fin.snoc_init_self w).symm⟩

private lemma neighborFinset_nonempty_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (v : V) :
    (G.neighborFinset v).Nonempty :=
  Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]; exact hd)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The probability mass function on `t`-step trajectories `Fin (t + 1) → V` of a simple random
walk on `G` starting uniformly in `S` and stepping uniformly to a `G`-neighbour at each step. -/
noncomputable def randomWalkPMF (hdeg : ∀ v, (G.neighborFinset v).Nonempty) :
    ∀ (t : ℕ) (S : Finset V), S.Nonempty → PMF (Fin (t + 1) → V)
  | 0, S, hS => (uniformFinsetPMF S hS).map (fun v _ ↦ v)
  | t + 1, S, hS => (randomWalkPMF hdeg t S hS).bind fun w ↦
      (uniformFinsetPMF (G.neighborFinset (w (Fin.last t))) (hdeg _)).map (Fin.snoc w)

@[simp] lemma randomWalkPMF_zero (hdeg : ∀ v, (G.neighborFinset v).Nonempty) (S : Finset V)
    (hS : S.Nonempty) :
    randomWalkPMF G hdeg 0 S hS = (uniformFinsetPMF S hS).map (fun v _ ↦ v) := by rfl

@[simp] lemma randomWalkPMF_succ (hdeg : ∀ v, (G.neighborFinset v).Nonempty) (t : ℕ)
    (S : Finset V) (hS : S.Nonempty) :
    randomWalkPMF G hdeg (t + 1) S hS = (randomWalkPMF G hdeg t S hS).bind fun w ↦
      (uniformFinsetPMF (G.neighborFinset (w (Fin.last t))) (hdeg _)).map (Fin.snoc w) := by rfl

/-- Exact point-mass formula for `randomWalkPMF`. -/
theorem randomWalkPMF_apply (hdeg : ∀ v, (G.neighborFinset v).Nonempty) (t : ℕ)
    {S : Finset V} (hS : S.Nonempty) (w : Fin (t + 1) → V) :
    randomWalkPMF G hdeg t S hS w =
      if w 0 ∈ S ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) then
        ((#S : ℝ≥0∞) * ∏ i : Fin t, (G.degree (w i.castSucc) : ℝ≥0∞))⁻¹ else 0 := by
  induction t with
  | zero =>
    rw [randomWalkPMF_zero, PMF.map_apply, tsum_eq_single (w 0)]
    · rw [ite_eq_left (funext fun i ↦ congrArg w (Fin.eq_zero i)), uniformFinsetPMF_apply]; simp
    · exact fun v hv ↦ ite_eq_right fun hw ↦ hv (congrFun hw 0).symm
  | succ t ih =>
    rw [randomWalkPMF_succ, PMF.bind_apply, tsum_eq_single (Fin.init w)]
    · have hmap : (uniformFinsetPMF (G.neighborFinset (Fin.init w (Fin.last t))) (hdeg _)).map
          (Fin.snoc (Fin.init w)) w = if G.Adj (w (Fin.last t).castSucc) (w (Fin.last t).succ) then
            (G.degree (w (Fin.last t).castSucc) : ℝ≥0∞)⁻¹ else 0 := by
        rw [PMF.map_apply, tsum_eq_single (w (Fin.last (t + 1)))]
        · rw [ite_eq_left (Fin.snoc_init_self w).symm, uniformFinsetPMF_apply]
          have hmem : w (Fin.last (t + 1)) ∈ G.neighborFinset (Fin.init w (Fin.last t)) ↔
              G.Adj (w (Fin.last t).castSucc) (w (Fin.last t).succ) := by
            rw [mem_neighborFinset, Fin.init_def, Fin.succ_last]
          by_cases hlast : G.Adj (w (Fin.last t).castSucc) (w (Fin.last t).succ)
          · rw [ite_eq_left (hmem.mpr hlast), ite_eq_left hlast, G.card_neighborFinset_eq_degree]
            rfl
          · rw [ite_eq_right (mt hmem.mp hlast), ite_eq_right hlast]
        · exact fun v hv ↦ ite_eq_right fun hw ↦ hv (eq_snoc_iff.mp hw).2
      rw [ih (Fin.init w), hmap]; have h0 : Fin.init w 0 = w 0 := rfl
      have hadj_iff : (∀ i : Fin (t + 1), G.Adj (w i.castSucc) (w i.succ)) ↔
          (∀ i : Fin t, G.Adj (Fin.init w i.castSucc) (Fin.init w i.succ)) ∧
            G.Adj (w (Fin.last t).castSucc) (w (Fin.last t).succ) := by
        rw [Fin.forall_fin_succ']; rfl
      by_cases hw0 : Fin.init w 0 ∈ S ∧
          ∀ i : Fin t, G.Adj (Fin.init w i.castSucc) (Fin.init w i.succ)
      · rw [ite_eq_left hw0]
        by_cases hlast : G.Adj (w (Fin.last t).castSucc) (w (Fin.last t).succ)
        · rw [ite_eq_left hlast, ite_eq_left ⟨h0 ▸ hw0.1, hadj_iff.mpr ⟨hw0.2, hlast⟩⟩,
            Fin.prod_univ_castSucc]
          have hprod_eq : (∏ i : Fin t, (G.degree (Fin.init w i.castSucc) : ℝ≥0∞)) =
              ∏ i : Fin t, (G.degree (w i.castSucc.castSucc) : ℝ≥0∞) := rfl
          rw [hprod_eq, ← mul_assoc, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
            (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _)))]
        · rw [ite_eq_right hlast, mul_zero, ite_eq_right fun ⟨_, ha⟩ ↦ hlast (hadj_iff.mp ha).2]
      · rw [ite_eq_right hw0, zero_mul,
          ite_eq_right fun ⟨h1, ha⟩ ↦ hw0 ⟨h0.symm ▸ h1, (hadj_iff.mp ha).1⟩]
    · intro w' hw'; suffices (uniformFinsetPMF (G.neighborFinset (w' (Fin.last t))) (hdeg _)).map
          (Fin.snoc w') w = 0 by rw [this, mul_zero]
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ ite_eq_right fun h ↦ hw' (eq_snoc_iff.mp h).1

/-- Real-valued point-mass formula for `randomWalkPMF`. -/
theorem randomWalkPMF_toReal_apply (hdeg : ∀ v, (G.neighborFinset v).Nonempty) (t : ℕ)
    {S : Finset V} (hS : S.Nonempty) (w : Fin (t + 1) → V) :
    (randomWalkPMF G hdeg t S hS w).toReal =
      if w 0 ∈ S ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) then
        ((#S : ℝ) * ∏ i : Fin t, (G.degree (w i.castSucc) : ℝ))⁻¹ else 0 := by
  rw [randomWalkPMF_apply G hdeg t hS w]; split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod]; simp
  · exact ENNReal.toReal_zero

end RandomWalkPMF

/-! ### 2. $t$-Step Stay Probabilities and Degree-Square Formula -/

section StayProb

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of `t`-step `G`-walks `Fin (t + 1) → V` whose vertices all lie in `S`. -/
def stayWalkFinset (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    Finset (Fin (t + 1) → V) :=
  Finset.univ.filter fun w ↦
    (∀ i : Fin (t + 1), w i ∈ S) ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ)

lemma stayWalkFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    stayWalkFinset G t S = Finset.univ.filter fun w ↦
      (∀ i : Fin (t + 1), w i ∈ S) ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) := by rfl

@[simp, grind =] lemma mem_stayWalkFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {S : Finset V} {w : Fin (t + 1) → V} :
    w ∈ stayWalkFinset G t S ↔
      (∀ i : Fin (t + 1), w i ∈ S) ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) := by
  simp [stayWalkFinset_def]

@[simp] lemma stayWalkFinset_empty (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    stayWalkFinset G t ∅ = ∅ := by
  ext w; simp only [mem_stayWalkFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun h _ ↦ h 0

/-- The probability $P_t(S) = \mathbb{P}(W^S_1, \dots, W^S_t \in S)$ that a `t`-step simple random
walk on `G` starting uniformly in `S` stays inside `S` for all `t` steps (`0` if degenerate). -/
noncomputable def stayProb (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) : ℝ :=
  if h : (∀ v, (G.neighborFinset v).Nonempty) ∧ S.Nonempty then
    ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) → V ↦ ∀ i : Fin t, w i.succ ∈ S),
      (randomWalkPMF G h.1 t S h.2 w).toReal else 0

lemma stayProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    stayProb G t S = if h : (∀ v, (G.neighborFinset v).Nonempty) ∧ S.Nonempty then
      ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) → V ↦ ∀ i : Fin t, w i.succ ∈ S),
        (randomWalkPMF G h.1 t S h.2 w).toReal else 0 := by rfl

/-- The ordered pair $P_t(R, B) = (P_t(R), P_t(B)) \in \mathbb{R}^2$ of `t`-step stay probabilities
for two vertex subsets `R` and `B`. -/
noncomputable def stayProbPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R B : Finset V) : ℝ × ℝ := (stayProb G t R, stayProb G t B)

lemma stayProbPair_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (R B : Finset V) :
    stayProbPair G t R B = (stayProb G t R, stayProb G t B) := by rfl

@[simp, grind =] lemma stayProbPair_fst (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R B : Finset V) : (stayProbPair G t R B).1 = stayProb G t R := by rfl

@[simp, grind =] lemma stayProbPair_snd (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R B : Finset V) : (stayProbPair G t R B).2 = stayProb G t B := by rfl

@[simp] lemma stayProbPair_swap (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R B : Finset V) : (stayProbPair G t R B).swap = stayProbPair G t B R := by rfl

@[simp] lemma stayProb_empty (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    stayProb G t ∅ = 0 := by simp [stayProb_def]

lemma stayProb_eq_sum_randomWalkPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (G.neighborFinset v).Nonempty) {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    stayProb G t S =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) → V ↦ ∀ i : Fin t, w i.succ ∈ S),
        (randomWalkPMF G hdeg t S hS w).toReal := by simp [stayProb_def, hdeg, hS]

lemma stayProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    0 ≤ stayProb G t S := by
  rw [stayProb_def]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · exact le_rfl

lemma stayProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    stayProb G t S ≤ 1 := by
  rw [stayProb_def]; split_ifs
  · exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.sum_toReal_eq_one _)
  · exact zero_le_one

lemma stayProbPair_mem_unitSquare (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R B : Finset V) : stayProbPair G t R B ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  rw [stayProbPair_def]
  exact ⟨⟨stayProb_nonneg G t R, stayProb_le_one G t R⟩,
    ⟨stayProb_nonneg G t B, stayProb_le_one G t B⟩⟩

lemma stayProb_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (G.neighborFinset v).Nonempty) {S : Finset V} (hS : S.Nonempty) :
    stayProb G 0 S = 1 := by
  rw [stayProb_eq_sum_randomWalkPMF G hdeg hS 0]
  have : Finset.univ.filter (fun w : Fin 1 → V ↦ ∀ i : Fin 0, w i.succ ∈ S) = Finset.univ := by
    ext w; simp
  rw [this, PMF.sum_toReal_eq_one]

lemma stayProb_eq_sum_stayWalkFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (G.neighborFinset v).Nonempty) {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    stayProb G t S = ∑ w ∈ stayWalkFinset G t S,
      ((#S : ℝ) * ∏ i : Fin t, (G.degree (w i.castSucc) : ℝ))⁻¹ := by
  rw [stayProb_eq_sum_randomWalkPMF G hdeg hS t]
  have hsub : stayWalkFinset G t S ⊆
      Finset.univ.filter (fun w : Fin (t + 1) → V ↦ ∀ i : Fin t, w i.succ ∈ S) := fun w hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i ↦ (mem_stayWalkFinset.mp hw).1 i.succ
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_; obtain ⟨hwS, hwadj⟩ := mem_stayWalkFinset.mp hw
    rw [randomWalkPMF_toReal_apply G hdeg t hS w, ite_eq_left ⟨hwS 0, hwadj⟩]
  · intro w hw hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact (randomWalkPMF_toReal_apply G hdeg t hS w).trans (ite_eq_right fun ⟨hw0, hwadj⟩ ↦
      hnot (mem_stayWalkFinset.mpr ⟨Fin.forall_fin_succ.mpr ⟨hw0, hw⟩, hwadj⟩))

lemma card_stayWalkFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(stayWalkFinset G 1 S) = internalDegreeSum G S := by
  rw [internalDegreeSum_def]; simp_rw [inducedDegree_def]
  rw [← Finset.card_sigma S fun u ↦ G.neighborFinset u ∩ S]
  refine Finset.card_bij (fun w _ ↦ ⟨w 0, w 1⟩) ?_ ?_ ?_
  · intro w hw; obtain ⟨hwS, hwadj⟩ := mem_stayWalkFinset.mp hw
    exact Finset.mem_sigma.mpr ⟨hwS 0, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (hwadj 0), hwS 1⟩⟩
  · intro w₁ _ w₂ _ h
    obtain ⟨h0, h1⟩ := Sigma.mk.inj_iff.mp h; have h1' : w₁ 1 = w₂ 1 := eq_of_heq h1
    ext i; fin_cases i <;> assumption
  · rintro ⟨u, v⟩ hp; simp only [Finset.mem_sigma, Finset.mem_inter, mem_neighborFinset] at hp
    refine ⟨![u, v], mem_stayWalkFinset.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
    · fin_cases i; exacts [hp.1, hp.2.2]
    · fin_cases i; exact hp.2.1

/-- Counting $2$-step walks in `S` by their middle vertex gives `∑ v ∈ S, d_S(v) ^ 2`. -/
theorem card_stayWalkFinset_two (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(stayWalkFinset G 2 S) = ∑ v ∈ S, inducedDegree G S v ^ 2 := by
  have hsigma : #(S.sigma fun u ↦ (G.neighborFinset u ∩ S) ×ˢ (G.neighborFinset u ∩ S)) =
      ∑ v ∈ S, inducedDegree G S v ^ 2 := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_product, sq, inducedDegree_def]
  rw [← hsigma]; refine Finset.card_bij (fun w _ ↦ ⟨w 1, (w 0, w 2)⟩) ?_ ?_ ?_
  · intro w hw; obtain ⟨hwS, hwadj⟩ := mem_stayWalkFinset.mp hw
    exact Finset.mem_sigma.mpr ⟨hwS 1, Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hwadj 0).symm, hwS 0⟩,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hwadj 1), hwS 2⟩⟩⟩
  · intro w₁ _ w₂ _ h
    obtain ⟨h1, hp⟩ := Sigma.mk.inj_iff.mp h; obtain ⟨h0, h2⟩ := Prod.mk.inj (eq_of_heq hp)
    ext i; fin_cases i <;> assumption
  · rintro ⟨u, ⟨x, z⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_inter, mem_neighborFinset] at hp
    refine ⟨![x, u, z], mem_stayWalkFinset.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
    · fin_cases i; exacts [hp.2.1.2, hp.1, hp.2.2.2]
    · fin_cases i; exacts [hp.2.1.1.symm, hp.2.2.1]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a `d`-regular graph with `0 < d`, `P_t(S) = |stayWalkFinset G t S| / (|S| d^t)` for every
nonempty `S`. -/
theorem stayProb_eq_card_stayWalkFinset {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) {S : Finset V} (hS : S.Nonempty) (t : ℕ) :
    stayProb G t S = (#(stayWalkFinset G t S) : ℝ) / (#S * (d : ℝ) ^ t) := by
  rw [stayProb_eq_sum_stayWalkFinset G (neighborFinset_nonempty_of_regular hreg hd) hS t]
  have hprod : ∀ w : Fin (t + 1) → V,
      ∏ i : Fin t, (G.degree (w i.castSucc) : ℝ) = (d : ℝ) ^ t := fun _ ↦ by simp [hreg.degree_eq]
  simp_rw [hprod, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- On a `d`-regular graph with `0 < d`, `P_1(S) = 1 - |∂(S)| / (d |S|)` for any nonempty `S`. -/
theorem stayProb_one {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {S : Finset V} (hS : S.Nonempty) :
    stayProb G 1 S = 1 - (#(G.edgeBoundaryFinset S) : ℝ) / (d * #S) := by
  rw [stayProb_eq_card_stayWalkFinset hreg hd hS 1, card_stayWalkFinset_one G, pow_one]
  have hsum : (internalDegreeSum G S : ℝ) + (#(G.edgeBoundaryFinset S) : ℝ) = d * #S := by
    exact_mod_cast internalDegreeSum_add_card_edgeBoundaryFinset hreg S
  have hmul_ne : (d : ℝ) * #S ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [mul_comm (#S : ℝ) (d : ℝ), eq_sub_iff_add_eq, ← add_div, hsum, div_self hmul_ne]

/-- On a nonempty `d`-regular graph with `0 < d`, any balanced $2$-colouring `(R, B)` satisfies
`P_1(R) = P_1(B)`. -/
theorem stayProb_one_eq_of_isBalancedColoring [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    stayProb G 1 R = stayProb G 1 B := by
  rw [stayProb_one hreg hd hbal.nonempty_left, stayProb_one hreg hd hbal.nonempty_right,
    hbal.edgeBoundaryFinset_eq G, hbal.card_eq]

/-- On a `d`-regular graph with `0 < d`, `P_2(S) = (∑ v ∈ S, d_S(v)^2) / (|S| d^2)` for any
nonempty `S`. -/
theorem stayProb_two_eq_sum_sq_div {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) {S : Finset V} (hS : S.Nonempty) :
    stayProb G 2 S = (∑ v ∈ S, (inducedDegree G S v : ℝ) ^ 2) / (#S * (d : ℝ) ^ 2) := by
  rw [stayProb_eq_card_stayWalkFinset hreg hd hS 2, card_stayWalkFinset_two G]; push_cast; rfl

/-- On a nonempty `n`-vertex `d`-regular graph with `0 < d`, any balanced $2$-colouring `(R, B)`
satisfies `P_2(R) = (2 / (n d^2)) ∑ v ∈ R, d_R(v)^2`. -/
theorem stayProb_two_eq_sum_sq [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    stayProb G 2 R =
      (2 / (Fintype.card V * (d : ℝ) ^ 2)) * ∑ v ∈ R, (inducedDegree G R v : ℝ) ^ 2 := by
  rw [stayProb_two_eq_sum_sq_div hreg hd hbal.nonempty_left]
  have hcard : (Fintype.card V : ℝ) = 2 * (#R : ℝ) := by exact_mod_cast hbal.two_mul_card_left.symm
  rw [hcard]; ring

/-- Degree-class expansion `P_2(R) = (2 / (n d^2)) ∑_{i=1}^d i^2 |R_i|` for any balanced
$2$-colouring `(R, B)` of a nonempty `d`-regular graph with `0 < d`. -/
theorem stayProb_two_eq_sum_degreeClass [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    stayProb G 2 R = (2 / (Fintype.card V * (d : ℝ) ^ 2)) *
      ∑ i ∈ Finset.Icc 1 d, (i : ℝ) ^ 2 * #(degreeClass G R i) := by
  rw [stayProb_two_eq_sum_sq hreg hd hbal,
    sum_degreeClass_Icc_one hreg R (f := fun i : ℕ ↦ (i : ℝ) ^ 2) (by simp)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul, mul_comm]

/-- Graph isomorphisms preserve `t`-step stay probabilities. -/
theorem stayProb_map_iso {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] (e : G ≃g G') (t : ℕ) (S : Finset V) :
    stayProb G' t (S.map e.toEquiv.toEmbedding) = stayProb G t S := by
  have hdeg_iff : (∀ v', (G'.neighborFinset v').Nonempty) ↔ ∀ v, (G.neighborFinset v).Nonempty :=
    ⟨fun h v ↦ let ⟨u', hu'⟩ := h (e v); ⟨e.symm u', (G.mem_neighborFinset _ _).mpr
      (e.map_rel_iff.mp (by simpa using (G'.mem_neighborFinset _ _).mp hu'))⟩,
      fun h v' ↦ let ⟨u, hu⟩ := h (e.symm v'); ⟨e u, (G'.mem_neighborFinset _ _).mpr
        (by simpa using e.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hu))⟩⟩
  by_cases h : (∀ v, (G.neighborFinset v).Nonempty) ∧ S.Nonempty
  · have h' : (∀ v', (G'.neighborFinset v').Nonempty) ∧
        (S.map e.toEquiv.toEmbedding).Nonempty := ⟨hdeg_iff.mpr h.1, h.2.map⟩
    rw [stayProb_eq_sum_stayWalkFinset G h.1 h.2 t,
      stayProb_eq_sum_stayWalkFinset G' h'.1 h'.2 t, Finset.card_map]
    let ew : (Fin (t + 1) → V) ≃ (Fin (t + 1) → V') := Equiv.piCongrRight fun _ ↦ e.toEquiv
    refine Finset.sum_equiv ew.symm ?_ ?_
    · intro w'
      simp only [mem_stayWalkFinset, Finset.mem_map_equiv, ew, Equiv.piCongrRight_symm_apply]
      exact and_congr Iff.rfl (forall_congr' fun _ ↦ e.symm.map_rel_iff.symm)
    · intro w' _; have hprod : (∏ i : Fin t, (G'.degree (w' i.castSucc) : ℝ)) =
          ∏ i : Fin t, (G.degree ((ew.symm w') i.castSucc) : ℝ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmap := inducedDegree_map_iso (G := G') (G' := G) e.symm Finset.univ (w' i.castSucc)
        simp only [Finset.map_univ_equiv, inducedDegree_univ] at hmap; exact_mod_cast hmap.symm
      rw [hprod]
  · have h' : ¬((∀ v', (G'.neighborFinset v').Nonempty) ∧
        (S.map e.toEquiv.toEmbedding).Nonempty) := by rwa [hdeg_iff, Finset.map_nonempty]
    rw [stayProb_def, stayProb_def]; split_ifs; simp_all

lemma stayProbPair_map_iso {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] (e : G ≃g G') (t : ℕ) (R B : Finset V) :
    stayProbPair G' t (R.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding) =
      stayProbPair G t R B := by
  rw [stayProbPair_def, stayProbPair_def]
  exact Prod.ext (stayProb_map_iso e t R) (stayProb_map_iso e t B)

end StayProb

/-! ### 3. Asymptotic Transit Sets $\mathcal{P}_t(\mathcal{G})$ and $\mathcal{P}(\mathcal{G})$ -/

section AsymptoticTransit

/-- The `t`-step asymptotic transit set of an indexed family of finite simple graphs `G`. -/
def asymptoticStepTransitSet (t : ℕ) {ι : Type*} {V : ι → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ ε > 0, ∃ k, ∃ R B : Finset (V k),
    IsBalancedColoring R B ∧ |stayProb (G k) t R - p.1| < ε ∧ |stayProb (G k) t B - p.2| < ε}

variable {ι : Type*} {V : ι → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]

/-- The `2`-step asymptotic transit set $\mathcal{P}(\mathcal{G})$ of an indexed family of finite
simple graphs `G`. -/
def asymptoticTransitSet (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] :
    Set (ℝ × ℝ) := asymptoticStepTransitSet 2 G

lemma asymptoticStepTransitSet_def (t : ℕ) (G : ∀ k, SimpleGraph (V k))
    [∀ k, DecidableRel (G k).Adj] : asymptoticStepTransitSet t G =
      {p : ℝ × ℝ | ∀ ε > 0, ∃ k, ∃ R B : Finset (V k), IsBalancedColoring R B ∧
        |stayProb (G k) t R - p.1| < ε ∧ |stayProb (G k) t B - p.2| < ε} := by rfl

lemma asymptoticTransitSet_def (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] :
    asymptoticTransitSet G = asymptoticStepTransitSet 2 G := by rfl

@[grind =] lemma mem_asymptoticStepTransitSet_iff {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {t : ℕ} {p : ℝ × ℝ} :
    p ∈ asymptoticStepTransitSet t G ↔ ∀ ε > 0, ∃ k, ∃ R B : Finset (V k), IsBalancedColoring R B ∧
      |stayProb (G k) t R - p.1| < ε ∧ |stayProb (G k) t B - p.2| < ε := by rfl

@[grind =] lemma mem_asymptoticTransitSet_iff {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {p : ℝ × ℝ} :
    p ∈ asymptoticTransitSet G ↔ ∀ ε > 0, ∃ k, ∃ R B : Finset (V k), IsBalancedColoring R B ∧
      |stayProb (G k) 2 R - p.1| < ε ∧ |stayProb (G k) 2 B - p.2| < ε := by rfl

/-- `asymptoticStepTransitSet t G` is topologically closed in $\mathbb{R}^2$. -/
theorem isClosed_asymptoticStepTransitSet (t : ℕ) (G : ∀ k, SimpleGraph (V k))
    [∀ k, DecidableRel (G k).Adj] : IsClosed (asymptoticStepTransitSet t G) := by
  refine closure_subset_iff_isClosed.mp fun p hp ε hε ↦ ?_
  obtain ⟨q, hq, hqp⟩ := Metric.mem_closure_iff.mp hp (ε / 2) (half_pos hε)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hqp
  obtain ⟨k, R, B, hbal, hR, hB⟩ := mem_asymptoticStepTransitSet_iff.mp hq (ε / 2) (half_pos hε)
  obtain ⟨_, _⟩ := abs_lt.mp hR; obtain ⟨_, _⟩ := abs_lt.mp hB
  obtain ⟨_, _⟩ := abs_lt.mp hqp.1; obtain ⟨_, _⟩ := abs_lt.mp hqp.2
  exact ⟨k, R, B, hbal, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- `asymptoticTransitSet G` is topologically closed in $\mathbb{R}^2$. -/
theorem isClosed_asymptoticTransitSet (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] :
    IsClosed (asymptoticTransitSet G) := by
  rw [asymptoticTransitSet_def]; exact isClosed_asymptoticStepTransitSet 2 G

lemma stayProbPair_mem_asymptoticStepTransitSet {t : ℕ} (G : ∀ k, SimpleGraph (V k))
    [∀ k, DecidableRel (G k).Adj] (k : ι) {R B : Finset (V k)} (hbal : IsBalancedColoring R B) :
    stayProbPair (G k) t R B ∈ asymptoticStepTransitSet t G :=
  mem_asymptoticStepTransitSet_iff.mpr fun ε hε ↦ ⟨k, R, B, hbal, by simpa using hε,
    by simpa using hε⟩

lemma stayProbPair_mem_asymptoticTransitSet (G : ∀ k, SimpleGraph (V k))
    [∀ k, DecidableRel (G k).Adj] (k : ι) {R B : Finset (V k)} (hbal : IsBalancedColoring R B) :
    stayProbPair (G k) 2 R B ∈ asymptoticTransitSet G := by
  rw [asymptoticTransitSet_def]; exact stayProbPair_mem_asymptoticStepTransitSet G k hbal

lemma asymptoticStepTransitSet_subset_of_forall {t : ℕ} {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {T : Set (ℝ × ℝ)} (hT : IsClosed T)
    (hmem : ∀ k, ∀ R B : Finset (V k), IsBalancedColoring R B → stayProbPair (G k) t R B ∈ T) :
    asymptoticStepTransitSet t G ⊆ T := by
  intro p hp; rw [← hT.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, R, B, hbal, hR, hB⟩ := mem_asymptoticStepTransitSet_iff.mp hp ε hε
  refine ⟨stayProbPair (G k) t R B, hmem k R B hbal, ?_⟩; rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Real.dist_eq, abs_sub_comm] using hR,
    by simpa [Real.dist_eq, abs_sub_comm] using hB⟩

lemma asymptoticTransitSet_subset_of_forall {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {T : Set (ℝ × ℝ)} (hT : IsClosed T)
    (hmem : ∀ k, ∀ R B : Finset (V k), IsBalancedColoring R B → stayProbPair (G k) 2 R B ∈ T) :
    asymptoticTransitSet G ⊆ T := by
  rw [asymptoticTransitSet_def]; exact asymptoticStepTransitSet_subset_of_forall hT hmem

lemma asymptoticStepTransitSet_subset_unitSquare (t : ℕ) (G : ∀ k, SimpleGraph (V k))
    [∀ k, DecidableRel (G k).Adj] : asymptoticStepTransitSet t G ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
  asymptoticStepTransitSet_subset_of_forall (isClosed_Icc.prod isClosed_Icc) fun k R B _ ↦
    stayProbPair_mem_unitSquare (G k) t R B

lemma swap_mem_asymptoticStepTransitSet {G : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (G k).Adj]
    {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ asymptoticStepTransitSet t G) :
    p.swap ∈ asymptoticStepTransitSet t G :=
  mem_asymptoticStepTransitSet_iff.mpr fun ε hε ↦
    let ⟨k, R, B, hbal, hR, hB⟩ := mem_asymptoticStepTransitSet_iff.mp hp ε hε
    ⟨k, B, R, hbal.symm, hB, hR⟩

@[simp] lemma swap_mem_asymptoticStepTransitSet_iff {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {t : ℕ} {p : ℝ × ℝ} :
    p.swap ∈ asymptoticStepTransitSet t G ↔ p ∈ asymptoticStepTransitSet t G :=
  ⟨fun h ↦ by simpa using swap_mem_asymptoticStepTransitSet h, swap_mem_asymptoticStepTransitSet⟩

lemma swap_mem_asymptoticTransitSet {G : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (G k).Adj]
    {p : ℝ × ℝ} (hp : p ∈ asymptoticTransitSet G) : p.swap ∈ asymptoticTransitSet G := by
  rw [asymptoticTransitSet_def] at hp ⊢; exact swap_mem_asymptoticStepTransitSet hp

@[simp] lemma swap_mem_asymptoticTransitSet_iff {G : ∀ k, SimpleGraph (V k)}
    [∀ k, DecidableRel (G k).Adj] {p : ℝ × ℝ} :
    p.swap ∈ asymptoticTransitSet G ↔ p ∈ asymptoticTransitSet G :=
  ⟨fun h ↦ by simpa using swap_mem_asymptoticTransitSet h, swap_mem_asymptoticTransitSet⟩

end AsymptoticTransit

/-! ### 4. Non-Vacuity Benchmark Witnesses on Cycle Graphs -/

section Benchmarks

private lemma stayProb_two_cycleGraph {n : ℕ} {S : Finset (Fin (n + 3))} (c s : ℕ)
    (hS : S.Nonempty) (hc : #S = c)
    (hs : ∑ v ∈ S, #((cycleGraph (n + 3)).neighborFinset v ∩ S) ^ 2 = s) :
    stayProb (cycleGraph (n + 3)) 2 S = (s : ℝ) / (c * 4) := by
  have hreg : (cycleGraph (n + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  rw [stayProb_two_eq_sum_sq_div hreg (by decide) hS, hc]
  simp_rw [inducedDegree_def]
  have h : ∑ v ∈ S, (#((cycleGraph (n + 3)).neighborFinset v ∩ S) : ℝ) ^ 2 = s := by
    exact_mod_cast hs
  rw [h]; ring

/-- The consecutive subsets `{0, 1}` and `{2, 3}` form a balanced $2$-colouring of `Fin 4`. -/
theorem isBalancedColoring_cycleGraph_four_consecutive :
    IsBalancedColoring ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by decide

/-- On `cycleGraph 4`, the consecutive colouring `({0, 1}, {2, 3})` has $2$-step stay pair
`(1 / 4, 1 / 4)`. -/
theorem stayProbPair_cycleGraph_four_consecutive :
    stayProbPair (cycleGraph 4) 2 ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) =
      (1 / 4, 1 / 4) := by
  rw [stayProbPair_def, stayProb_two_cycleGraph 2 2 (by decide) (by decide) (by decide),
    stayProb_two_cycleGraph 2 2 (by decide) (by decide) (by decide)]; norm_num

/-- The alternating subsets `{0, 2}` and `{1, 3}` form a balanced $2$-colouring of `Fin 4`. -/
theorem isBalancedColoring_cycleGraph_four_alternating :
    IsBalancedColoring ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) := by decide

/-- On `cycleGraph 4`, the alternating colouring `({0, 2}, {1, 3})` has stay pair `(0, 0)`. -/
theorem stayProbPair_cycleGraph_four_alternating :
    stayProbPair (cycleGraph 4) 2 ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) =
      (0, 0) := by
  rw [stayProbPair_def, stayProb_two_cycleGraph 2 0 (by decide) (by decide) (by decide),
    stayProb_two_cycleGraph 2 0 (by decide) (by decide) (by decide)]; norm_num

/-- On `cycleGraph 8`, `({0, 1, 3, 4}, {2, 5, 6, 7})` has asymmetric stay pair `(1 / 4, 3 / 8)`. -/
theorem stayProbPair_cycleGraph_eight_asymmetric :
    IsBalancedColoring ({0, 1, 3, 4} : Finset (Fin 8)) ({2, 5, 6, 7} : Finset (Fin 8)) ∧
      stayProbPair (cycleGraph 8) 2
        ({0, 1, 3, 4} : Finset (Fin 8)) ({2, 5, 6, 7} : Finset (Fin 8)) = (1 / 4, 3 / 8) := by
  refine ⟨by decide, ?_⟩
  rw [stayProbPair_def, stayProb_two_cycleGraph 4 4 (by decide) (by decide) (by decide),
    stayProb_two_cycleGraph 4 6 (by decide) (by decide) (by decide)]; norm_num

end Benchmarks

end Papers.arxiv_2307_06054
