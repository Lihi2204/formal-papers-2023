module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_11971.Basic

/-!
# Small-$\beta$ Estimates for Switchover on General Graphs

Small-parameter bounds on expected infected counts under bond percolation with uniform fixed-size
random seed sets, together with the resulting central-vs-uniform seeding gap and uniform degree
condition, formalized from `swtichover_2023_april.tex`.

## Main declarations

- **Refined small-$\beta$ expansion**: `expectedInfectedRand_smallBeta_rem_bounds`.
- **Absolute small-$\beta$ remainder bound**:
  `abs_expectedInfectedRand_sub_smallBeta_le`.
- **Small-$\beta$ seeding advantage**: `expectedInfectedRand_sub_ge_of_smallBeta`,
  `expectedInfectedRand_sub_ge_of_smallBeta_density`.
- **Uniform degree condition**: `smallBeta_uniform_deg_cond_of_avgDeg_sub`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - Section 3.2.1 Lemma `\label{LEM:SMALL-BETA-STRONG-X}`:
    `expectedInfectedRand_smallBeta_rem_bounds`.
  - Section 2.3 Lemma `\label{LEM:SMALL-BETA-STRONG}`:
    `abs_expectedInfectedRand_sub_smallBeta_le`.
  - Section 2.3 Corollary `\label{COR:SMALL-BETA-MAIN}` (Equations `\label{EQ:AVE-DEG}` and
    `\label{EQ:SMALL-BETA-CHOICE}`): `expectedInfectedRand_sub_ge_of_smallBeta`,
    `expectedInfectedRand_sub_ge_of_smallBeta_density`.
  - Section 2.3 Remark after Corollary `\label{COR:SMALL-BETA-MAIN}`:
    `smallBeta_uniform_deg_cond_of_avgDeg_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

section SmallBetaHelpers

private lemma one_sub_pow_ge_sub_choose_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (d : ℕ) :
    (d : ℝ) * β - (d.choose 2 : ℝ) * β ^ 2 ≤ 1 - (1 - β) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hchoose : ((d + 1).choose 2 : ℝ) = (d.choose 2 : ℝ) + (d : ℝ) := by
      have hnat : (d + 1).choose 2 = d.choose 2 + d := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact_mod_cast hnat
    have hmul : (1 - β) * ((d : ℝ) * β - (d.choose 2 : ℝ) * β ^ 2) ≤
        (1 - β) * (1 - (1 - β) ^ d) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hβ1)
    have hpoly : 0 ≤ (d.choose 2 : ℝ) * β ^ 3 := by positivity
    calc
      ((d + 1 : ℕ) : ℝ) * β - ((d + 1).choose 2 : ℝ) * β ^ 2
          = (1 - β) * ((d : ℝ) * β - (d.choose 2 : ℝ) * β ^ 2) + β -
              (d.choose 2 : ℝ) * β ^ 3 := by
        rw [Nat.cast_succ, hchoose]
        ring
      _ ≤ (1 - β) * ((d : ℝ) * β - (d.choose 2 : ℝ) * β ^ 2) + β := sub_le_self _ hpoly
      _ ≤ (1 - β) * (1 - (1 - β) ^ d) + β := add_le_add hmul le_rfl
      _ = 1 - (1 - β) ^ (d + 1) := by
        rw [pow_succ']
        ring

private lemma one_sub_pow_le_mul {β : ℝ} (hβ1 : β ≤ 1) (d : ℕ) :
    1 - (1 - β) ^ d ≤ (d : ℝ) * β := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : (1 - β) * (1 - (1 - β) ^ d) ≤ (1 - β) * ((d : ℝ) * β) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hβ1)
    have hsq : 0 ≤ (d : ℝ) * β ^ 2 := by positivity
    calc
      1 - (1 - β) ^ (d + 1) = (1 - β) * (1 - (1 - β) ^ d) + β := by
        rw [pow_succ']
        ring
      _ ≤ (1 - β) * ((d : ℝ) * β) + β := add_le_add hmul le_rfl
      _ = ((d + 1 : ℕ) : ℝ) * β - (d : ℝ) * β ^ 2 := by
        rw [Nat.cast_succ]
        ring
      _ ≤ ((d + 1 : ℕ) : ℝ) * β := sub_le_self _ hsq

private lemma cast_choose_two_eq (d : ℕ) :
    (d.choose 2 : ℝ) = ((d : ℝ) ^ 2 - (d : ℝ)) / 2 := by
  have hnat : 2 * d.choose 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
  have hcast : 2 * (d.choose 2 : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := by
    cases d with
    | zero => simp
    | succ m =>
      have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hreal, Nat.cast_succ]
      ring
  linarith

private lemma bernoulliHomMeasure_real_forall_false {ι : Type*} (p : unitInterval) (W : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ i ∈ W, ω i = false} =
      (1 - (p : ℝ)) ^ W.card := by
  have hS : {ω : ι → Bool | ∀ i ∈ W, ω i = false} =
      ⋂ i ∈ W, (fun ω : ι → Bool ↦ ω i) ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp
  rw [bernoulliHomMeasure_def, measureReal_def, hS,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_eval_bernoulliProdMeasure _))
      W (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
  have hprod : ∏ i ∈ W, (bernoulliProdMeasure (fun _ : ι ↦ p)
      ((fun ω : ι → Bool ↦ ω i) ⁻¹' ({false} : Set Bool))).toReal =
      ∏ _i ∈ W, (1 - (p : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (bernoulliProdMeasure (fun _ : ι ↦ p)).real {ω | ω i = false} = 1 - (p : ℝ)
    exact bernoulliProdMeasure_real_eval_false (fun _ ↦ p) i
  rw [hprod, Finset.prod_const]

private lemma bernoulliHomMeasure_real_exists_true {ι : Type*} (p : unitInterval) (W : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∃ i ∈ W, ω i = true} =
      1 - (1 - (p : ℝ)) ^ W.card := by
  have hFmeas : MeasurableSet {ω : ι → Bool | ∀ i ∈ W, ω i = false} := by
    rw [show {ω : ι → Bool | ∀ i ∈ W, ω i = false} =
        ⋂ i ∈ W, (fun ω : ι → Bool ↦ ω i) ⁻¹' ({false} : Set Bool) by ext ω; simp]
    exact Finset.measurableSet_biInter W fun i _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply i)
  have hcompl : {ω : ι → Bool | ∃ i ∈ W, ω i = true} =
      {ω : ι → Bool | ∀ i ∈ W, ω i = false}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, exists_prop]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    cases ω i <;> simp
  rw [hcompl, measureReal_compl hFmeas, bernoulliHomMeasure_real_forall_false]
  simp [measureReal_def]

private lemma bernoulliHomMeasure_real_true_and_exists_true {ι : Type*} (p : unitInterval)
    {e₀ : ι} {W : Finset ι} (he₀ : e₀ ∉ W) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ω e₀ = true ∧ ∃ e ∈ W, ω e = true} =
      (p : ℝ) * (1 - (1 - (p : ℝ)) ^ W.card) := by
  classical
  let E₀ : Set (ι → Bool) := {ω | ω e₀ = true}
  let F : Set (ι → Bool) := {ω | ∀ e ∈ W, ω e = false}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_singleton true).preimage (measurable_pi_apply e₀)
  have hF_meas : MeasurableSet F := by
    rw [show F = ⋂ e ∈ W, (fun ω : ι → Bool ↦ ω e) ⁻¹' ({false} : Set Bool) by ext ω; simp [F]]
    exact Finset.measurableSet_biInter W fun e _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply e)
  have hset : {ω : ι → Bool | ω e₀ = true ∧ ∃ e ∈ W, ω e = true} = E₀ \ (E₀ ∩ F) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, E₀, F]
    constructor
    · rintro ⟨h0, e, heW, hωe⟩
      exact ⟨h0, fun ⟨_, hF⟩ ↦ Bool.false_ne_true ((hF e heW).symm.trans hωe)⟩
    · rintro ⟨h0, hnot⟩
      refine ⟨h0, ?_⟩
      have hnot' : ¬ ∀ e ∈ W, ω e = false := fun h ↦ hnot ⟨h0, h⟩
      rw [not_forall] at hnot'
      obtain ⟨e, he⟩ := hnot'
      rw [not_imp] at he
      exact ⟨e, he.1, Bool.eq_true_of_not_eq_false he.2⟩
  have hEF : E₀ ∩ F = ⋂ e ∈ insert e₀ W,
      (fun ω : ι → Bool ↦ ω e) ⁻¹' (if e = e₀ then ({true} : Set Bool) else {false}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_insert,
      Set.mem_preimage, E₀, F]
    constructor
    · rintro ⟨h0, hW⟩ e (rfl | heW)
      · simpa using h0
      · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ heW)
        simpa [hne] using hW e heW
    · intro h
      refine ⟨by simpa using h e₀ (Or.inl rfl), fun e heW ↦ ?_⟩
      have hne : e ≠ e₀ := fun h' ↦ he₀ (h' ▸ heW)
      simpa [hne] using h e (Or.inr heW)
  have hEF_meas : MeasurableSet (E₀ ∩ F) := hE₀_meas.inter hF_meas
  have hEF_prob : (bernoulliHomMeasure ι p).real (E₀ ∩ F) = (p : ℝ) * (1 - (p : ℝ)) ^ W.card := by
    rw [bernoulliHomMeasure_def, measureReal_def, hEF,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_eval_bernoulliProdMeasure _))
        (insert e₀ W) (fun _ _ ↦ .of_discrete), Finset.prod_insert he₀, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    have h0 : (bernoulliProdMeasure (fun _ : ι ↦ p)
        ((fun ω : ι → Bool ↦ ω e₀) ⁻¹'
          (if e₀ = e₀ then ({true} : Set Bool) else {false}))).toReal = (p : ℝ) := by
      simp only [ite_true]
      change (bernoulliProdMeasure (fun _ : ι ↦ p)).real {ω | ω e₀ = true} = (p : ℝ)
      exact bernoulliProdMeasure_real_eval_true (fun _ ↦ p) e₀
    have hW : ∏ e ∈ W, (bernoulliProdMeasure (fun _ : ι ↦ p)
        ((fun ω : ι → Bool ↦ ω e) ⁻¹'
          (if e = e₀ then ({true} : Set Bool) else {false}))).toReal =
        (1 - (p : ℝ)) ^ W.card := by
      have hcongr : ∏ e ∈ W, (bernoulliProdMeasure (fun _ : ι ↦ p)
          ((fun ω : ι → Bool ↦ ω e) ⁻¹'
            (if e = e₀ then ({true} : Set Bool) else {false}))).toReal =
          ∏ _e ∈ W, (1 - (p : ℝ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
        simp only [hne, ite_false]
        change (bernoulliProdMeasure (fun _ : ι ↦ p)).real {ω | ω e = false} = 1 - (p : ℝ)
        exact bernoulliProdMeasure_real_eval_false (fun _ ↦ p) e
      rw [hcongr, Finset.prod_const]
    rw [h0, hW]
  have hE₀_prob : (bernoulliHomMeasure ι p).real E₀ = (p : ℝ) := by
    rw [bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_eval_true (fun _ ↦ p) e₀
  rw [hset, measureReal_sdiff Set.inter_subset_left hEF_meas, hE₀_prob, hEF_prob]
  ring

private lemma bondMeasure_real_exists_adj_mem_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) (v : V) :
    (G.bondMeasure β).real {ω | ∃ u ∈ S, (G.bondOpenGraph ω).Adj v u} =
      1 - (1 - (β : ℝ)) ^ (G.neighborSet v ∩ (S : Set V)).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let E_S : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ∃ u ∈ S, G.Adj v u ∧ e.1 = s(v, u)
  have hcard : E_S.card = (G.neighborSet v ∩ (S : Set V)).ncard := by
    have hsub : (S.filter fun u ↦ G.Adj v u).card = E_S.card := by
      refine Finset.card_bij (fun u hu ↦ ⟨s(v, u), G.mem_edgeSet.mpr (Finset.mem_filter.mp hu).2⟩)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun e he ↦ ?_)
      · rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hadj, rfl⟩
      · have h1 := (Finset.mem_filter.mp hu₁).2
        have heq1 : s(v, u₁) = s(v, u₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp heq1 with ⟨_, rfl⟩ | ⟨hvu₂, hu₁v⟩
        · rfl
        · exact False.elim (h1.ne hu₁v.symm)
      · obtain ⟨u, huS, hadj, he_eq⟩ := (Finset.mem_filter.mp he).2
        exact ⟨u, Finset.mem_filter.mpr ⟨huS, hadj⟩, Subtype.ext he_eq.symm⟩
    rw [← hsub, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [G.mem_neighborSet, and_comm]
  have hevent : {ω : G.edgeSet → Bool | ∃ u ∈ S, (G.bondOpenGraph ω).Adj v u} =
      {ω : G.edgeSet → Bool | ∃ e ∈ E_S, ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, bondOpenGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and,
      E_S]
    constructor
    · rintro ⟨u, huS, hadj, hω⟩
      exact ⟨⟨s(v, u), G.mem_edgeSet.mpr hadj⟩, ⟨u, huS, hadj, rfl⟩, hω⟩
    · rintro ⟨e, ⟨u, huS, hadj, he_eq⟩, hω⟩
      have hsub : (⟨s(v, u), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e := Subtype.ext he_eq.symm
      exact ⟨u, huS, hadj, hsub ▸ hω⟩
  rw [hevent, G.bondMeasure_def, bernoulliHomMeasure_real_exists_true, hcard]

private lemma bondMeasure_real_adj_and_exists_adj_ne_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) {v u : V} (hvu : G.Adj v u) :
    (G.bondMeasure β).real
        {ω | (G.bondOpenGraph ω).Adj v u ∧ ∃ w' : V, w' ≠ v ∧ (G.bondOpenGraph ω).Adj u w'} =
      (β : ℝ) * (1 - (1 - (β : ℝ)) ^ ((G.neighborSet u).ncard - 1)) := by
  classical
  let _ := Fintype.ofFinite V
  let e₀ : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hvu⟩
  let W : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ∃ w' : V, G.Adj u w' ∧ w' ≠ v ∧ e.1 = s(u, w')
  have he₀ : e₀ ∉ W := by
    intro hmem
    obtain ⟨w', _, hw'v, heq⟩ := (Finset.mem_filter.mp hmem).2
    rcases Sym2.eq_iff.mp heq with ⟨hvu_eq, _⟩ | ⟨hvw', _⟩
    · exact hvu.ne hvu_eq
    · exact hw'v hvw'.symm
  have hcard : W.card = (G.neighborSet u).ncard - 1 := by
    have hfilt : (Finset.univ.filter fun w' : V ↦ G.Adj u w' ∧ w' ≠ v).card = W.card := by
      refine Finset.card_bij
        (fun w' hw' ↦ ⟨s(u, w'), G.mem_edgeSet.mpr (Finset.mem_filter.mp hw').2.1⟩)
        (fun w' hw' ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)
      · rcases Finset.mem_filter.mp hw' with ⟨_, hadj, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hadj, hne, rfl⟩
      · have h1 := (Finset.mem_filter.mp hw₁).2.1
        have heq1 : s(u, w₁) = s(u, w₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp heq1 with ⟨_, rfl⟩ | ⟨huw₂, hw₁u⟩
        · rfl
        · exact False.elim (h1.ne hw₁u.symm)
      · obtain ⟨w', hadj, hne, he_eq⟩ := (Finset.mem_filter.mp he).2
        exact ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hne⟩, Subtype.ext he_eq.symm⟩
    have hset : (G.neighborSet u \ {v}).ncard = (G.neighborSet u).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem ((G.mem_neighborSet u v).mpr hvu.symm)
    rw [← hfilt, ← Set.ncard_coe_finset, ← hset]
    congr 1
    ext w'
    simp [G.mem_neighborSet]
  have hevent : {ω : G.edgeSet → Bool |
      (G.bondOpenGraph ω).Adj v u ∧ ∃ w' : V, w' ≠ v ∧ (G.bondOpenGraph ω).Adj u w'} =
      {ω : G.edgeSet → Bool | ω e₀ = true ∧ ∃ e ∈ W, ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, bondOpenGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and,
      W]
    constructor
    · rintro ⟨⟨_, hω₀⟩, w', hw'v, hadj, hω'⟩
      exact ⟨hω₀, ⟨s(u, w'), G.mem_edgeSet.mpr hadj⟩, ⟨w', hadj, hw'v, rfl⟩, hω'⟩
    · rintro ⟨hω₀, e, ⟨w', hadj, hw'v, he_eq⟩, hω'⟩
      have hsub : (⟨s(u, w'), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e := Subtype.ext he_eq.symm
      exact ⟨⟨hvu, hω₀⟩, w', hw'v, hadj, hsub ▸ hω'⟩
  rw [hevent, G.bondMeasure_def, bernoulliHomMeasure_real_true_and_exists_true β he₀, hcard]

private lemma mem_infectedSet_notMem_imp_adj_or_two_step {V : Type*} {H : SimpleGraph V}
    {S : Finset V} {v : V} (hv : v ∉ S) (hinf : v ∈ infectedSet H (S : Set V)) :
    (∃ u ∈ S, H.Adj v u) ∨ ∃ u : V, H.Adj v u ∧ ∃ w' : V, w' ≠ v ∧ H.Adj u w' := by
  classical
  rw [mem_infectedSet] at hinf
  obtain ⟨w, hwS, hr⟩ := hinf
  obtain ⟨q⟩ := hr.symm
  rcases q.toPath with ⟨p_walk, hp_path⟩
  cases p_walk with
  | nil => exact False.elim (hv hwS)
  | cons hadj_vu p' =>
    cases p' with
    | nil => exact Or.inl ⟨_, hwS, hadj_vu⟩
    | cons hadj_uw' p'' =>
      refine Or.inr ⟨_, hadj_vu, _, ?_, hadj_uw'⟩
      have hnd := hp_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      intro heq
      apply hnd.1
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr (heq ▸ p''.start_mem_support)

private lemma sum_ncard_sq_sub_ncard_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (((G.neighborSet v).ncard : ℝ) ^ 2 - ((G.neighborSet v).ncard : ℝ)) =
      (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (Fintype.card V : ℝ) := by
  rw [Finset.sum_sub_distrib]
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hVpos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    have h1 : ∑ v : V, ((G.neighborSet v).ncard : ℝ) ^ 2 =
        avgSqDeg G Finset.univ * (Fintype.card V : ℝ) := by
      rw [avgSqDeg_def G, Finset.card_univ, div_mul_cancel₀ _ hVpos]
    have h2 : ∑ v : V, ((G.neighborSet v).ncard : ℝ) =
        avgDeg G Finset.univ * (Fintype.card V : ℝ) := by
      rw [avgDeg_def G, Finset.card_univ, div_mul_cancel₀ _ hVpos]
    rw [h1, h2]
    ring

private lemma expectedInfected_lower_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) :
    (S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) -
        (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
          (Fintype.card V : ℝ) ≤
      expectedInfected G β S := by
  classical
  rw [expectedInfected_eq_sum_prob G, ← Finset.sum_add_sum_compl S]
  have hS : ∑ v ∈ S,
      (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} =
      (S.card : ℝ) := by
    have hcongr : ∑ v ∈ S,
        (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} =
        ∑ _v ∈ S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huniv : {ω : G.edgeSet → Bool |
          v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact subset_infectedSet (G.bondOpenGraph ω) (S : Set V) hv
      rw [huniv]
      simp [measureReal_def]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSc : ∑ v ∈ Sᶜ,
      ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) * (β : ℝ) -
        ∑ v ∈ Sᶜ, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 ≤
      ∑ v ∈ Sᶜ,
        (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hsub : {ω : G.edgeSet → Bool | ∃ u ∈ S, (G.bondOpenGraph ω).Adj v u} ⊆
        {ω : G.edgeSet → Bool | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} := by
      rintro ω ⟨u, huS, hadj⟩
      exact mem_infectedSet (G.bondOpenGraph ω) (S : Set V) v |>.mpr
        ⟨u, huS, hadj.symm.reachable⟩
    have hmono : 1 - (1 - (β : ℝ)) ^ (G.neighborSet v ∩ (S : Set V)).ncard ≤
        (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} := by
      rw [← bondMeasure_real_exists_adj_mem_eq G β S v]
      exact measureReal_mono hsub
    have hpoly := one_sub_pow_ge_sub_choose_two β.2.1 β.2.2 (G.neighborSet v ∩ (S : Set V)).ncard
    have hchoose_le : ((G.neighborSet v ∩ (S : Set V)).ncard.choose 2 : ℝ) ≤
        ((G.neighborSet v).ncard.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2
        (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
    have hquad : (((G.neighborSet v ∩ (S : Set V)).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 ≤
        (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hchoose_le (sq_nonneg _)
    linarith
  have hlin : ∑ v ∈ Sᶜ, ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) * (β : ℝ) =
      (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← interedgesCount_eq_sum_ncard_inter G Sᶜ S,
      interedgesCount_comm G, interedgesCount_compl_eq_ncard_edgeBoundarySet G, mul_comm]
  have hquad_le : ∑ v ∈ Sᶜ, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) := by
    have hsum_sub : ∑ v ∈ Sᶜ, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 ≤
        ∑ v : V, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    have hsum_eval : ∑ v : V, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) * (β : ℝ) ^ 2 =
        (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
          (Fintype.card V : ℝ) := by
      rw [← Finset.sum_mul]
      have hcast : ∑ v : V, (((G.neighborSet v).ncard.choose 2 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (Fintype.card V : ℝ) := by
        simp_rw [cast_choose_two_eq, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
        rw [← Finset.mul_sum, sum_ncard_sq_sub_ncard_eq G]
        ring
      rw [hcast]
      ring
    exact hsum_sub.trans_eq hsum_eval
  linarith

private lemma expectedInfected_upper_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) :
    expectedInfected G β S ≤
      (S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) +
        (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
          (Fintype.card V : ℝ) := by
  classical
  rw [expectedInfected_eq_sum_prob G, ← Finset.sum_add_sum_compl S]
  have hS : ∑ v ∈ S,
      (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} ≤
      (S.card : ℝ) := by
    have hle : ∑ v ∈ S,
        (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} ≤
        ∑ _v ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ measureReal_le_one
    simpa using hle
  have hSc : ∑ v ∈ Sᶜ,
      (G.bondMeasure β).real {ω | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} ≤
      ∑ v ∈ Sᶜ, ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) * (β : ℝ) +
        ∑ v ∈ Sᶜ, (β : ℝ) ^ 2 *
          ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv' : v ∉ S := Finset.mem_compl.mp hv
    let A₁ : Set (G.edgeSet → Bool) := {ω | ∃ u ∈ S, (G.bondOpenGraph ω).Adj v u}
    let A₂ : V → Set (G.edgeSet → Bool) := fun u ↦
      {ω | (G.bondOpenGraph ω).Adj v u ∧ ∃ w' : V, w' ≠ v ∧ (G.bondOpenGraph ω).Adj u w'}
    have hcover : {ω : G.edgeSet → Bool | v ∈ infectedSet (G.bondOpenGraph ω) (S : Set V)} ⊆
        A₁ ∪ ⋃ u ∈ Finset.univ.filter (G.Adj v), A₂ u := by
      intro ω hω
      rcases mem_infectedSet_notMem_imp_adj_or_two_step hv' hω with
        ⟨u, huS, hadj⟩ | ⟨u, hadj, w', hw'v, hadj'⟩
      · exact Or.inl ⟨u, huS, hadj⟩
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨u, ?_, hadj, w', hw'v, hadj'⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.bondOpenGraph_le ω hadj⟩
    have hunion : (G.bondMeasure β).real (A₁ ∪ ⋃ u ∈ Finset.univ.filter (G.Adj v), A₂ u) ≤
        (G.bondMeasure β).real A₁ +
          (G.bondMeasure β).real (⋃ u ∈ Finset.univ.filter (G.Adj v), A₂ u) :=
      measureReal_union_le A₁ (⋃ u ∈ Finset.univ.filter (G.Adj v), A₂ u)
    have hbi : (G.bondMeasure β).real (⋃ u ∈ Finset.univ.filter (G.Adj v), A₂ u) ≤
        ∑ u ∈ Finset.univ.filter (G.Adj v), (G.bondMeasure β).real (A₂ u) :=
      measureReal_biUnion_finset_le (Finset.univ.filter (G.Adj v)) A₂
    have hA₁ : (G.bondMeasure β).real A₁ ≤
        ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) * (β : ℝ) := by
      rw [bondMeasure_real_exists_adj_mem_eq G β S v]
      exact one_sub_pow_le_mul β.2.2 _
    have hA₂ : ∑ u ∈ Finset.univ.filter (G.Adj v), (G.bondMeasure β).real (A₂ u) ≤
        (β : ℝ) ^ 2 * ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
      have h1_le : 1 ≤ (G.neighborSet u).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvu.symm⟩
      have hcast_sub : (((G.neighborSet u).ncard - 1 : ℕ) : ℝ) =
          ((G.neighborSet u).ncard : ℝ) - 1 := by
        rw [Nat.cast_sub h1_le, Nat.cast_one]
      rw [bondMeasure_real_adj_and_exists_adj_ne_eq G β hvu]
      have hpoly := one_sub_pow_le_mul β.2.2 ((G.neighborSet u).ncard - 1)
      have hmul := mul_le_mul_of_nonneg_left hpoly β.2.1
      rw [hcast_sub] at hmul
      linarith
    exact (measureReal_mono hcover).trans (hunion.trans (add_le_add hA₁ (hbi.trans hA₂)))
  have hlin : ∑ v ∈ Sᶜ, ((G.neighborSet v ∩ (S : Set V)).ncard : ℝ) * (β : ℝ) =
      (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← interedgesCount_eq_sum_ncard_inter G Sᶜ S,
      interedgesCount_comm G, interedgesCount_compl_eq_ncard_edgeBoundarySet G, mul_comm]
  have hquad_le : ∑ v ∈ Sᶜ, (β : ℝ) ^ 2 *
        ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) ≤
      (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) := by
    have hnonneg : ∀ v : V, 0 ≤ (β : ℝ) ^ 2 *
        ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) := fun v ↦ by
      refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun u hu ↦ ?_)
      have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
      have h1_le : 1 ≤ (G.neighborSet u).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvu.symm⟩
      have h1_le_real : (1 : ℝ) ≤ ((G.neighborSet u).ncard : ℝ) := by exact_mod_cast h1_le
      linarith
    have hsum_sub : ∑ v ∈ Sᶜ, (β : ℝ) ^ 2 *
          ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) ≤
        ∑ v : V, (β : ℝ) ^ 2 *
          ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg v
    have hsum_eval : ∑ v : V, (β : ℝ) ^ 2 *
          ∑ u ∈ Finset.univ.filter (G.Adj v), (((G.neighborSet u).ncard : ℝ) - 1) =
        (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
          (Fintype.card V : ℝ) := by
      rw [← Finset.mul_sum]
      have hswap : ∑ v : V, ∑ u ∈ Finset.univ.filter (G.Adj v),
            (((G.neighborSet u).ncard : ℝ) - 1) =
          ∑ u : V, ((G.neighborSet u).ncard : ℝ) * (((G.neighborSet u).ncard : ℝ) - 1) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hsum_u : ∑ v : V, (if G.Adj v u then (((G.neighborSet u).ncard : ℝ) - 1) else 0) =
            ∑ _v ∈ Finset.univ.filter (G.Adj u), (((G.neighborSet u).ncard : ℝ) - 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [G.adj_comm]
        have hcard_u : (Finset.univ.filter (G.Adj u)).card = (G.neighborSet u).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext v
          simp [G.mem_neighborSet]
        rw [hsum_u, Finset.sum_const, nsmul_eq_mul, hcard_u]
      have hsq : ∑ u : V, ((G.neighborSet u).ncard : ℝ) * (((G.neighborSet u).ncard : ℝ) - 1) =
          (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (Fintype.card V : ℝ) := by
        simp_rw [mul_sub_one, ← sq]
        exact sum_ncard_sq_sub_ncard_eq G
      rw [hswap, hsq]
      ring
    exact hsum_sub.trans_eq hsum_eval
  linarith

end SmallBetaHelpers

section SmallBetaResults

/-- Refined small-$\beta$ expansion (`LEM:SMALL-BETA-STRONG-X`): for $L \subseteq V$ with
$2 \le |L|$, $k \le |L|$, and $\beta \in [0, 1]$, the remainder
$R = \mathbb{E}(|G^\beta(\mathbf{S})|) - \big(k + k\big(\overline{\deg}(L) -
\frac{k - 1}{|L| - 1}\frac{e(L, L)}{|L|}\big)\beta\big)$ satisfies
$-\frac{1}{2}(\overline{\deg^2}(V) - \overline{\deg}(V))\beta^2 |V| \le R \le
(\overline{\deg^2}(V) - \overline{\deg}(V))\beta^2 |V|$.
The upper bound directly sums over all length-$2$ simple paths $v - u - w'$ ($w' \ne v$) rather
than proper length-$2$ paths, yielding the same sharp $(\overline{\deg^2}(V) -
\overline{\deg}(V))\beta^2 |V|$ bound without requiring the union-bound independence claim on
proper paths. -/
theorem expectedInfectedRand_smallBeta_rem_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) (β : unitInterval) :
    -(1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) ≤
      expectedInfectedRand G β L k -
        ((k : ℝ) + (k : ℝ) * (avgDeg G L -
          (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
            ((interedgesCount G L L : ℝ) / (L.card : ℝ))) * (β : ℝ)) ∧
    expectedInfectedRand G β L k -
        ((k : ℝ) + (k : ℝ) * (avgDeg G L -
          (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
            ((interedgesCount G L L : ℝ) / (L.card : ℝ))) * (β : ℝ)) ≤
      (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) := by
  classical
  have hprob : IsProbabilityMeasure (uniSubsetMeasure L k) :=
    isProbabilityMeasure_uniSubsetMeasure hk
  let c_lo : ℝ := (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
    (Fintype.card V : ℝ)
  let c_hi : ℝ := (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
    (Fintype.card V : ℝ)
  have hint_card : ∫ S : Finset V, (S.card : ℝ) ∂uniSubsetMeasure L k =
      (k : ℝ) := by
    rw [integral_uniSubsetMeasure]
    have hsum : ∑ S ∈ L.powersetCard k, (S.card : ℝ) =
        ∑ _S ∈ L.powersetCard k, (k : ℝ) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    have hpos : ((L.powersetCard k).card : ℝ) ≠ 0 := by
      have hne := Finset.powersetCard_nonempty.mpr hk
      exact Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]
  have hint_bd := integral_ncard_edgeBoundarySet_uniSubsetMeasure G hL hk
  have hlo_int : ∫ S : Finset V,
        ((S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) - c_lo)
        ∂uniSubsetMeasure L k ≤ expectedInfectedRand G β L k := by
    rw [expectedInfectedRand_def]
    exact integral_mono (integrable_uniSubsetMeasure L k _)
      (integrable_uniSubsetMeasure L k _) (expectedInfected_lower_bound G β)
  have hhi_int : expectedInfectedRand G β L k ≤ ∫ S : Finset V,
        ((S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) + c_hi)
        ∂uniSubsetMeasure L k := by
    rw [expectedInfectedRand_def]
    exact integral_mono (integrable_uniSubsetMeasure L k _)
      (integrable_uniSubsetMeasure L k _) (expectedInfected_upper_bound G β)
  have hlo_eval : ∫ S : Finset V,
        ((S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) - c_lo)
        ∂uniSubsetMeasure L k =
      (k : ℝ) + (k : ℝ) * (avgDeg G L - (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
        ((interedgesCount G L L : ℝ) / (L.card : ℝ))) * (β : ℝ) - c_lo := by
    rw [integral_sub
      (integrable_uniSubsetMeasure L k _) (integrable_const c_lo),
      integral_add (integrable_uniSubsetMeasure L k _)
        (integrable_uniSubsetMeasure L k _),
      integral_const_mul, integral_const, smul_eq_mul]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, hint_card, hint_bd]
    ring
  have hhi_eval : ∫ S : Finset V,
        ((S.card : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) + c_hi)
        ∂uniSubsetMeasure L k =
      (k : ℝ) + (k : ℝ) * (avgDeg G L - (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
        ((interedgesCount G L L : ℝ) / (L.card : ℝ))) * (β : ℝ) + c_hi := by
    rw [integral_add
      (integrable_uniSubsetMeasure L k _) (integrable_const c_hi),
      integral_add (integrable_uniSubsetMeasure L k _)
        (integrable_uniSubsetMeasure L k _),
      integral_const_mul, integral_const, smul_eq_mul]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, hint_card, hint_bd]
    ring
  rw [hlo_eval] at hlo_int
  rw [hhi_eval] at hhi_int
  dsimp only [c_lo, c_hi] at hlo_int hhi_int
  constructor <;> linarith

/-- Absolute small-$\beta$ remainder bound (`LEM:SMALL-BETA-STRONG`): for $L \subseteq V$ with
$2 \le |L|$, $k \le |L|$, and $\beta \in [0, 1]$,
$\big|\mathbb{E}(|G^\beta(\mathbf{S})|) - \big(k + k\big(\overline{\deg}(L) -
\frac{k - 1}{|L| - 1}\frac{e(L, L)}{|L|}\big)\beta\big)\big| \le
\overline{\deg^2}(V)\beta^2 |V|$. -/
theorem abs_expectedInfectedRand_sub_smallBeta_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : Finset V} {k : ℕ} (hL : 2 ≤ L.card) (hk : k ≤ L.card) (β : unitInterval) :
    |expectedInfectedRand G β L k -
        ((k : ℝ) + (k : ℝ) * (avgDeg G L -
          (((k : ℝ) - 1) / ((L.card : ℝ) - 1)) *
            ((interedgesCount G L L : ℝ) / (L.card : ℝ))) * (β : ℝ))| ≤
      avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
  obtain ⟨hlo, hhi⟩ := expectedInfectedRand_smallBeta_rem_bounds G hL hk β
  have hdeg_nonneg : 0 ≤ avgDeg G Finset.univ := avgDeg_nonneg G Finset.univ
  have hdeg_le : avgDeg G Finset.univ ≤ avgSqDeg G Finset.univ :=
    avgDeg_le_avgSqDeg G Finset.univ
  have hcoeff_nonneg : 0 ≤ (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by positivity
  have hsub_le : avgSqDeg G Finset.univ - avgDeg G Finset.univ ≤ avgSqDeg G Finset.univ := by
    linarith
  have hM_hi : (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
      (Fintype.card V : ℝ) ≤ avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hsub_le hcoeff_nonneg
    calc
      (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 * (Fintype.card V : ℝ)
          = (avgSqDeg G Finset.univ - avgDeg G Finset.univ) *
              ((β : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by ring
      _ ≤ avgSqDeg G Finset.univ * ((β : ℝ) ^ 2 * (Fintype.card V : ℝ)) := hmul
      _ = avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by ring
  have hM_lo : -(avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ)) ≤
      -(1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) := by
    have hhalf_le : (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) ≤
        avgSqDeg G Finset.univ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf_le hcoeff_nonneg
    have hmul' : (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
        (Fintype.card V : ℝ) ≤ avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
      calc
        (1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ) * (β : ℝ) ^ 2 *
            (Fintype.card V : ℝ)
            = ((1 / 2 : ℝ) * (avgSqDeg G Finset.univ - avgDeg G Finset.univ)) *
                ((β : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by ring
        _ ≤ avgSqDeg G Finset.univ * ((β : ℝ) ^ 2 * (Fintype.card V : ℝ)) := hmul
        _ = avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) := by ring
    linarith only [hmul']
  exact abs_le.mpr ⟨hM_lo.trans hlo, hhi.trans hM_hi⟩

/-- Small-$\beta$ central-vs-uniform seeding gap (`COR:SMALL-BETA-MAIN`): if
$2 \le |C|$, $1 \le k \le |C|$,
$\frac{|C| - k}{|C| - 1}\overline{\deg}(C) - \frac{|V| - k}{|V| - 1}\overline{\deg}(V) \ge c_1 > 0$,
and $0 < \beta \le \frac{1}{4}\frac{c_1}{\overline{\deg^2}(V)}\frac{k}{|V|}$, then
$\mathbb{E}(|G^\beta(\mathbf{S}_C)|) - \mathbb{E}(|G^\beta(\mathbf{S}_V)|) \ge
\frac{1}{2} c_1 \beta k$. -/
theorem expectedInfectedRand_sub_ge_of_smallBeta {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C : Finset V} {k : ℕ} {c₁ : ℝ} (hC : 2 ≤ C.card) (hk1 : 1 ≤ k) (hkC : k ≤ C.card)
    (hc₁ : 0 < c₁)
    (hdeg : ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C -
      ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ ≥ c₁)
    {β : unitInterval} (hβ_pos : 0 < (β : ℝ))
    (hβ_le : (β : ℝ) ≤ (1 / 4 : ℝ) * (c₁ / avgSqDeg G Finset.univ) *
      ((k : ℝ) / Fintype.card V)) :
    expectedInfectedRand G β C k - expectedInfectedRand G β Finset.univ k ≥
      (1 / 2 : ℝ) * c₁ * (β : ℝ) * (k : ℝ) := by
  have hCn : C.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ C)
  have hV2 : 2 ≤ (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using hC.trans hCn
  have hkV : k ≤ (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using hkC.trans hCn
  have hr_pos : (0 : ℝ) < (C.card : ℝ) := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  have hrm1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hC.trans hCn
    linarith
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hC.trans hCn
    linarith
  have havgC_pos : 0 < avgDeg G C := by
    have hk_le_n : (k : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hkC.trans hCn
    have hcoeffV_nonneg : 0 ≤ ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr hk_le_n) hnm1_pos.le
    have h0 : 0 ≤ ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) *
        avgDeg G Finset.univ := mul_nonneg hcoeffV_nonneg (avgDeg_nonneg G Finset.univ)
    have hprod_pos : 0 < ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C := by
      linarith only [hc₁, hdeg, h0]
    by_contra hnot
    push Not at hnot
    have hle0 : avgDeg G C = 0 := le_antisymm hnot (avgDeg_nonneg G C)
    simp [hle0] at hprod_pos
  have havgSq_pos : 0 < avgSqDeg G Finset.univ := by
    classical
    have hex : ∃ v ∈ C, 0 < (G.neighborSet v).ncard := by
      by_contra hnone
      push Not at hnone
      have hzero : avgDeg G C = 0 := by
        rw [avgDeg_def G]
        have hsum : ∑ v ∈ C, ((G.neighborSet v).ncard : ℝ) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            rw [Nat.eq_zero_of_le_zero (hnone v hv), Nat.cast_zero]
        rw [hsum, zero_div]
      exact havgC_pos.ne' hzero
    obtain ⟨v, _, hv⟩ := hex
    have hv1 : (1 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hv
    have hsum_pos : 0 < ∑ u ∈ (Finset.univ : Finset V), ((G.neighborSet u).ncard : ℝ) ^ 2 := by
      have hsingle : (1 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ^ 2 := one_le_pow₀ hv1
      have hle := Finset.single_le_sum (f := fun u : V ↦ ((G.neighborSet u).ncard : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
      linarith only [hsingle, hle]
    rw [avgSqDeg_def G, Finset.card_univ]
    exact div_pos hsum_pos hn_pos
  have hRC := abs_le.mp (abs_expectedInfectedRand_sub_smallBeta_le G hC hkC β)
  have hRV := abs_le.mp (abs_expectedInfectedRand_sub_smallBeta_le G hV2 hkV β)
  have heCC : (interedgesCount G C C : ℝ) / (C.card : ℝ) ≤ avgDeg G C := by
    rw [div_le_iff₀ hr_pos, mul_comm]
    exact interedgesCount_self_le_card_mul_avgDeg G C
  have hC_lin : ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C ≤
      avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
        ((interedgesCount G C C : ℝ) / (C.card : ℝ)) := by
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hcoeff_nonneg : 0 ≤ ((k : ℝ) - 1) / ((C.card : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr hk1_ge) hrm1_pos.le
    have hmul := mul_le_mul_of_nonneg_left heCC hcoeff_nonneg
    have hident : avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) * avgDeg G C =
        ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C := by
      field_simp [hrm1_pos.ne']
      ring
    linarith only [hmul, hident]
  have heVV : (interedgesCount G Finset.univ Finset.univ : ℝ) /
      ((Finset.univ : Finset V).card : ℝ) = avgDeg G Finset.univ := by
    rw [interedgesCount_univ_eq_card_mul_avgDeg G, Finset.card_univ,
      mul_div_cancel_left₀ _ hn_pos.ne']
  have hV_lin : avgDeg G Finset.univ -
      (((k : ℝ) - 1) / (((Finset.univ : Finset V).card : ℝ) - 1)) *
        ((interedgesCount G Finset.univ Finset.univ : ℝ) /
          ((Finset.univ : Finset V).card : ℝ)) =
      ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ := by
    rw [heVV, Finset.card_univ]
    field_simp [hnm1_pos.ne']
    ring
  have hlin_diff : c₁ ≤
      (avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
        ((interedgesCount G C C : ℝ) / (C.card : ℝ))) -
      (avgDeg G Finset.univ -
        (((k : ℝ) - 1) / (((Finset.univ : Finset V).card : ℝ) - 1)) *
          ((interedgesCount G Finset.univ Finset.univ : ℝ) /
            ((Finset.univ : Finset V).card : ℝ))) := by
    linarith only [hdeg, hC_lin, hV_lin]
  have hquad_step : 2 * avgSqDeg G Finset.univ * (β : ℝ) * (Fintype.card V : ℝ) ≤
      (1 / 2 : ℝ) * c₁ * (k : ℝ) := by
    have hcoeff_pos : 0 ≤ 2 * avgSqDeg G Finset.univ * (Fintype.card V : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hβ_le hcoeff_pos
    have hsimp : 2 * avgSqDeg G Finset.univ * (Fintype.card V : ℝ) *
        ((1 / 4 : ℝ) * (c₁ / avgSqDeg G Finset.univ) * ((k : ℝ) / Fintype.card V)) =
        (1 / 2 : ℝ) * c₁ * (k : ℝ) := by
      field_simp [havgSq_pos.ne', hn_pos.ne']
      ring
    calc
      2 * avgSqDeg G Finset.univ * (β : ℝ) * (Fintype.card V : ℝ)
          = 2 * avgSqDeg G Finset.univ * (Fintype.card V : ℝ) * (β : ℝ) := by ring
      _ ≤ 2 * avgSqDeg G Finset.univ * (Fintype.card V : ℝ) *
            ((1 / 4 : ℝ) * (c₁ / avgSqDeg G Finset.univ) * ((k : ℝ) / Fintype.card V)) := hmul
      _ = (1 / 2 : ℝ) * c₁ * (k : ℝ) := hsimp
  have hquad_bound : 2 * avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
      (1 / 2 : ℝ) * c₁ * (β : ℝ) * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hquad_step hβ_pos.le
    calc
      2 * avgSqDeg G Finset.univ * (β : ℝ) ^ 2 * (Fintype.card V : ℝ)
          = (2 * avgSqDeg G Finset.univ * (β : ℝ) * (Fintype.card V : ℝ)) * (β : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * c₁ * (k : ℝ)) * (β : ℝ) := hmul
      _ = (1 / 2 : ℝ) * c₁ * (β : ℝ) * (k : ℝ) := by ring
  have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlin_scaled : c₁ * (β : ℝ) * (k : ℝ) ≤
      (k : ℝ) * (avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
        ((interedgesCount G C C : ℝ) / (C.card : ℝ))) * (β : ℝ) -
      (k : ℝ) * (avgDeg G Finset.univ -
        (((k : ℝ) - 1) / (((Finset.univ : Finset V).card : ℝ) - 1)) *
          ((interedgesCount G Finset.univ Finset.univ : ℝ) /
            ((Finset.univ : Finset V).card : ℝ))) * (β : ℝ) := by
    have hkβ : 0 ≤ (k : ℝ) * (β : ℝ) := mul_nonneg hk_nonneg hβ_pos.le
    have hmul := mul_le_mul_of_nonneg_right hlin_diff hkβ
    calc
      c₁ * (β : ℝ) * (k : ℝ) = c₁ * ((k : ℝ) * (β : ℝ)) := by ring
      _ ≤ ((avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
              ((interedgesCount G C C : ℝ) / (C.card : ℝ))) -
            (avgDeg G Finset.univ -
              (((k : ℝ) - 1) / (((Finset.univ : Finset V).card : ℝ) - 1)) *
                ((interedgesCount G Finset.univ Finset.univ : ℝ) /
                  ((Finset.univ : Finset V).card : ℝ)))) * ((k : ℝ) * (β : ℝ)) := hmul
      _ = (k : ℝ) * (avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
            ((interedgesCount G C C : ℝ) / (C.card : ℝ))) * (β : ℝ) -
          (k : ℝ) * (avgDeg G Finset.univ -
            (((k : ℝ) - 1) / (((Finset.univ : Finset V).card : ℝ) - 1)) *
              ((interedgesCount G Finset.univ Finset.univ : ℝ) /
                ((Finset.univ : Finset V).card : ℝ))) * (β : ℝ) := by ring
  linarith only [hRC.1, hRV.2, hquad_bound, hlin_scaled]

/-- Density form ($s = k / |V|$) of `expectedInfectedRand_sub_ge_of_smallBeta`. -/
theorem expectedInfectedRand_sub_ge_of_smallBeta_density {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C : Finset V} {k : ℕ} {c₁ : ℝ} (hC : 2 ≤ C.card) (hk1 : 1 ≤ k) (hkC : k ≤ C.card)
    (hc₁ : 0 < c₁)
    (hdeg : ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C -
      ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ ≥ c₁)
    {β : unitInterval} (hβ_pos : 0 < (β : ℝ))
    (hβ_le : (β : ℝ) ≤ (1 / 4 : ℝ) * (c₁ / avgSqDeg G Finset.univ) *
      ((k : ℝ) / Fintype.card V)) :
    expectedInfectedRand G β C k - expectedInfectedRand G β Finset.univ k ≥
      (1 / 2 : ℝ) * c₁ * (β : ℝ) * ((k : ℝ) / Fintype.card V) * (Fintype.card V : ℝ) := by
  have hCn : C.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ C)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmain := expectedInfectedRand_sub_ge_of_smallBeta G hC hk1 hkC hc₁ hdeg hβ_pos hβ_le
  have hrhs : (1 / 2 : ℝ) * c₁ * (β : ℝ) * ((k : ℝ) / Fintype.card V) * (Fintype.card V : ℝ) =
      (1 / 2 : ℝ) * c₁ * (β : ℝ) * (k : ℝ) := by
    field_simp [hn_ne]
  linarith

/-- Uniform-degree sufficient condition for the small-$\beta$ average-degree hypothesis: if
$2 \le |C|$, $\overline{\deg}(C) - \overline{\deg}(V) \ge c_0 > 0$, and
$k / |C| \le c_0 / (2\,\overline{\deg}(C))$, then
$\frac{|C| - k}{|C| - 1}\overline{\deg}(C) - \frac{|V| - k}{|V| - 1}\overline{\deg}(V) \ge
c_0 / 2$. -/
theorem smallBeta_uniform_deg_cond_of_avgDeg_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C : Finset V} {k : ℕ} {c₀ : ℝ} (hC : 2 ≤ C.card) (hc₀ : 0 < c₀)
    (hdeg₀ : avgDeg G C - avgDeg G Finset.univ ≥ c₀)
    (hk_div : (k : ℝ) / (C.card : ℝ) ≤ c₀ / (2 * avgDeg G C)) :
    ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C -
      ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ ≥
      c₀ / 2 := by
  have hCn : C.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ C)
  have hr_pos : (0 : ℝ) < (C.card : ℝ) := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  have hrm1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC
    linarith
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hC.trans hCn
    linarith
  have havgV_nonneg : 0 ≤ avgDeg G Finset.univ := avgDeg_nonneg G Finset.univ
  have hc₀_le_avgC : c₀ ≤ avgDeg G C := by linarith
  have havgC_pos : 0 < avgDeg G C := hc₀.trans_le hc₀_le_avgC
  have hdiv_le_half : c₀ / (2 * avgDeg G C) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  have hk_le_r : (k : ℝ) ≤ (C.card : ℝ) := by
    have h1 : (k : ℝ) / (C.card : ℝ) ≤ 1 := (hk_div.trans hdiv_le_half).trans (by norm_num)
    exact (div_le_one hr_pos).mp h1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hrm1_le_nm1 : (C.card : ℝ) - 1 ≤ (Fintype.card V : ℝ) - 1 := by
      have : (C.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hCn
      linarith
    have hinv_le : 1 / ((Fintype.card V : ℝ) - 1) ≤ 1 / ((C.card : ℝ) - 1) :=
      one_div_le_one_div_of_le hrm1_pos hrm1_le_nm1
    have havgV_le_avgC : avgDeg G Finset.univ ≤ avgDeg G C := by linarith
    have hrem_nonneg : 0 ≤ (1 / ((C.card : ℝ) - 1)) * avgDeg G C -
        (1 / ((Fintype.card V : ℝ) - 1)) * avgDeg G Finset.univ := by
      have h1 : (1 / ((Fintype.card V : ℝ) - 1)) * avgDeg G Finset.univ ≤
          (1 / ((C.card : ℝ) - 1)) * avgDeg G Finset.univ :=
        mul_le_mul_of_nonneg_right hinv_le havgV_nonneg
      have h2 : (1 / ((C.card : ℝ) - 1)) * avgDeg G Finset.univ ≤
          (1 / ((C.card : ℝ) - 1)) * avgDeg G C :=
        mul_le_mul_of_nonneg_left havgV_le_avgC (one_div_nonneg.mpr hrm1_pos.le)
      linarith
    have hsplit : ((C.card : ℝ) - (0 : ℕ)) / ((C.card : ℝ) - 1) * avgDeg G C -
        ((Fintype.card V : ℝ) - (0 : ℕ)) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ =
        (avgDeg G C - avgDeg G Finset.univ) +
          ((1 / ((C.card : ℝ) - 1)) * avgDeg G C -
            (1 / ((Fintype.card V : ℝ) - 1)) * avgDeg G Finset.univ) := by
      field_simp [hrm1_pos.ne', hnm1_pos.ne']
      ring
    rw [hsplit]
    linarith [hc₀.le]
  · have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hV_coeff_nonneg : 0 ≤ ((k : ℝ) - 1) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hk1_ge) hnm1_pos.le) havgV_nonneg
    have hcoeff_le : ((k : ℝ) - 1) / ((C.card : ℝ) - 1) ≤ (k : ℝ) / (C.card : ℝ) := by
      rw [div_le_div_iff₀ hrm1_pos hr_pos]
      have hlhs : ((k : ℝ) - 1) * (C.card : ℝ) = (k : ℝ) * (C.card : ℝ) - (C.card : ℝ) := by
        ring
      have hrhs : (k : ℝ) * ((C.card : ℝ) - 1) = (k : ℝ) * (C.card : ℝ) - (k : ℝ) := by ring
      linarith only [hk_le_r, hlhs, hrhs]
    have hC_err_le : ((k : ℝ) - 1) / ((C.card : ℝ) - 1) * avgDeg G C ≤ c₀ / 2 := by
      have h1 : ((k : ℝ) - 1) / ((C.card : ℝ) - 1) * avgDeg G C ≤
          ((k : ℝ) / (C.card : ℝ)) * avgDeg G C :=
        mul_le_mul_of_nonneg_right hcoeff_le havgC_pos.le
      have h2 : ((k : ℝ) / (C.card : ℝ)) * avgDeg G C ≤
          (c₀ / (2 * avgDeg G C)) * avgDeg G C :=
        mul_le_mul_of_nonneg_right hk_div havgC_pos.le
      have h3 : (c₀ / (2 * avgDeg G C)) * avgDeg G C = c₀ / 2 := by
        field_simp [havgC_pos.ne']
      linarith
    have hsplit : ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C -
        ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ =
        (avgDeg G C - avgDeg G Finset.univ) -
          ((k : ℝ) - 1) / ((C.card : ℝ) - 1) * avgDeg G C +
          ((k : ℝ) - 1) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ := by
      field_simp [hrm1_pos.ne', hnm1_pos.ne']
      ring
    rw [hsplit]
    linarith

end SmallBetaResults

end Papers.arxiv_2304_11971
