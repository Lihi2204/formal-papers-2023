module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barak Budnick, Ofer Biham, Eytan Katzav,
   "The distribution of shortest path lengths on trees of a given size in subcritical
   Erdos-Renyi networks", arXiv:2310.01591 (v1), https://arxiv.org/abs/2310.01591v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044310. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2310_01591.TreeSizeDist

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Finite-Network Erdős–Rényi Degree Distribution, Isolated Tree Components, and Asymptotics

This module establishes the finite-$N$ probabilistic derivations and large-network ($N \to \infty$)
limits connecting the Erdős–Rényi random graph model $G(N, p)$ with mean degree $c = (N - 1) p$ to
the asymptotic distributions in Barak Budnick, Ofer Biham, and Eytan Katzav, *The distribution of
shortest path lengths on trees of a given size in subcritical Erdős–Rényi networks*
(`arXiv:2310.01591v1`, Phys. Rev. E 108, 044310, 2023).

## Source correspondence

- `erFiniteDegreeProb`, `erdosRenyiMeasure_real_degree_eq`, `tendsto_erFiniteDegreeProb_atTop`:
  Section I binomial degree law in $G(N, c / (N - 1))$ and its Poisson limit Eq. (1).
- `erdosRenyiMeasure_real_labeledTreeComponent`: Section II Eq. (31), exact probability
  $p^{s - 1} (1 - p)^{\binom{s}{2} - (s - 1)} (1 - p)^{s(N - s)}$ that a prescribed $s$-vertex
  subset carries a fixed labeled tree isolated from the remainder of $G(N, p)$.
- `finiteExpectedTreeCountOfSize`, `tendsto_finiteExpectedTreeCountOfSize_div_N`,
  `tendsto_finiteExpectedTreeCountOfSize_div_N_eq_erExpectedTreeCountOfSize`: finite-$N$ expected
  number of isolated tree components of size $s$ and its asymptotic limit Eq. (34).
- `tendsto_finiteTreeSizeFraction`: asymptotic convergence of the isolated tree size fraction
  to Eq. (2).
- `asymptotic_pairConnProb_mul_N`, `asymptotic_pairConnProb_eq_erConnProb`: asymptotic pair
  connection probability Eq. (9) obtained by summing $\binom{s}{2} N_T(s) / N$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped Nat Topology

namespace Papers.arxiv_2310_01591

/-! ### Section I: Finite-`N` Binomial Degree Law and Poisson Limit (Eq. 1) -/

/-- Finite-network binomial degree distribution
$P_N(K = k) = \binom{N - 1}{k} p^k (1 - p)^{N - 1 - k}$ with $p = c / (N - 1)$ in an $N$-node
Erdős–Rényi network (Section I, Eq. 1). -/
@[expose] noncomputable def erFiniteDegreeProb (N : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  ((N - 1).choose k : ℝ) * (c / ((N : ℝ) - 1)) ^ k * (1 - c / ((N : ℝ) - 1)) ^ (N - 1 - k)

/-- Definitional unfolding of `erFiniteDegreeProb`. -/
theorem erFiniteDegreeProb_def (N : ℕ) (c : ℝ) (k : ℕ) :
    erFiniteDegreeProb N c k =
      ((N - 1).choose k : ℝ) * (c / ((N : ℝ) - 1)) ^ k *
        (1 - c / ((N : ℝ) - 1)) ^ (N - 1 - k) := rfl

private lemma bernoulliHomMeasure_real_card_filter_eq {ι : Type*} (p : unitInterval)
    (E : Finset ι) (k : ℕ) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | (E.filter fun e ↦ ω e = true).card = k} =
      (E.card.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (E.card - k) := by
  classical
  let S : Set ι := (E : Set ι)
  let B : Finset (S → Bool) :=
    Finset.univ.filter fun η : S → Bool ↦ (Finset.univ.filter fun x : S ↦ η x = true).card = k
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_B : MeasurableSet (B : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | (E.filter fun e ↦ ω e = true).card = k} =
      S.domRestrict ⁻¹' (B : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    suffices hcard : (E.filter fun e ↦ ω e = true).card =
        (Finset.univ.filter fun x : S ↦ S.domRestrict ω x = true).card by
      rw [hcard]
    refine Finset.card_bij (fun (e : ι) (he : e ∈ E.filter fun e ↦ ω e = true) ↦
      (⟨e, (Finset.mem_filter.mp he).1⟩ : S)) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · exact congrArg Subtype.val h
    · rw [Finset.mem_filter] at hx
      exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx.2⟩, Subtype.ext rfl⟩
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_B,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_apply_finset]
  have hterm : ∀ η ∈ B,
      (∏ x : S, (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat)) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (E.card - k) := by
    intro η hη
    have hk : (Finset.univ.filter fun x : S ↦ η x = true).card = k :=
      (Finset.mem_filter.mp hη).2
    have hnot_card : (Finset.univ.filter fun x : S ↦ ¬ η x = true).card = E.card - k := by
      have hdisj : Disjoint (Finset.univ.filter fun x : S ↦ η x = true)
          (Finset.univ.filter fun x : S ↦ ¬ η x = true) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : (Finset.univ.filter fun x : S ↦ η x = true) ∪
          (Finset.univ.filter fun x : S ↦ ¬ η x = true) = (Finset.univ : Finset S) := by
        ext x
        by_cases hx : η x = true <;> simp [hx]
      have hcardS : Fintype.card S = E.card := by simp [S]
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hk, hcardS] at hsum
      omega
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset S))
      (p := fun x : S ↦ η x = true)]
    have hp1 : (∏ x ∈ Finset.univ.filter (fun x : S ↦ η x = true),
        (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat)) = (p : ℝ) ^ k := by
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x : S ↦ η x = true),
          (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat) = (p : ℝ) := by
        intro x hx
        have htrue : η x = true := (Finset.mem_filter.mp hx).2
        simp [htrue]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hk]
    have hp2 : (∏ x ∈ Finset.univ.filter (fun x : S ↦ ¬ η x = true),
        (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat)) =
        (1 - (p : ℝ)) ^ (E.card - k) := by
      have hcongr : ∀ x ∈ Finset.univ.filter (fun x : S ↦ ¬ η x = true),
          (p : ℝ) ^ (η x).toNat * (1 - (p : ℝ)) ^ (1 - (η x).toNat) = 1 - (p : ℝ) := by
        intro x hx
        have hfalse : η x = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
        simp [hfalse]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hnot_card]
    rw [hp1, hp2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hB_card : B.card = E.card.choose k := by
    have hbij : B.card = ((Finset.univ : Finset S).powersetCard k).card := by
      refine Finset.card_bij (fun (η : S → Bool) _ ↦ Finset.univ.filter fun x : S ↦ η x = true)
        (fun η hη ↦ ?_) (fun η₁ _ η₂ _ h ↦ ?_) (fun T hT ↦ ?_)
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hη).2⟩
      · ext x
        have hmem : x ∈ Finset.univ.filter (fun y : S ↦ η₁ y = true) ↔
            x ∈ Finset.univ.filter (fun y : S ↦ η₂ y = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : η₁ x <;> cases h2 : η₂ x <;> simp_all
      · refine ⟨fun x : S ↦ decide (x ∈ T), ?_, ?_⟩
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hfilter : Finset.univ.filter (fun x : S ↦ x ∈ T) = T := by ext x; simp
          rw [hfilter]
          exact (Finset.mem_powersetCard.mp hT).2
        · ext x; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ]
    simp [S]
  rw [hB_card]
  ring

private def incidentEdges {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ v ∈ e.1

private lemma card_incidentEdges {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (incidentEdges v).card = Fintype.card V - 1 := by
  have hbij : (incidentEdges v).card = (Finset.univ.erase v).card := by
    refine Finset.card_bij
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (he : e ∈ incidentEdges v) ↦
        Sym2.Mem.other (Finset.mem_filter.mp he).2)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun u hu ↦ ?_)
    · have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h_eq
      have heq_sym : s(v, Sym2.Mem.other hv) = e.1 := Sym2.other_spec hv
      rw [h_eq] at heq_sym
      exact e.2 (heq_sym ▸ Sym2.mk_isDiag_iff.mpr rfl)
    · have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
      have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      calc
        e₁.1 = s(v, Sym2.Mem.other hv₁) := (Sym2.other_spec hv₁).symm
        _ = s(v, Sym2.Mem.other hv₂) := by rw [h]
        _ = e₂.1 := Sym2.other_spec hv₂
    · have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      let e : {e : Sym2 V // ¬ e.IsDiag} :=
        ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr huv.symm⟩
      have hv : v ∈ e.1 := Sym2.mem_mk_left v u
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
      have hspec : s(v, Sym2.Mem.other hv) = s(v, u) := Sym2.other_spec hv
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 huv.symm
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma degree_edgeBoolEquiv_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (v : V) [DecidableRel (edgeBoolEquiv V ω).Adj] :
    (edgeBoolEquiv V ω).degree v =
      ((incidentEdges v).filter fun e ↦ ω e = true).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun (u : V) (hu : u ∈ (edgeBoolEquiv V ω).neighborFinset v) ↦
      (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr
        ((edgeBoolEquiv V ω).ne_of_adj
          ((SimpleGraph.mem_neighborFinset _ v u).mp hu))⟩ :
        {e : Sym2 V // ¬ e.IsDiag}))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun e he ↦ ?_)
  · have hadj : (edgeBoolEquiv V ω).Adj v u := (SimpleGraph.mem_neighborFinset _ v u).mp hu
    obtain ⟨_, hω⟩ := (edgeBoolEquiv_adj V ω v u).mp hadj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩, hω⟩
  · have hvu₂ : v ≠ u₂ :=
      (edgeBoolEquiv V ω).ne_of_adj ((SimpleGraph.mem_neighborFinset _ v u₂).mp hu₂)
    have heq : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hvu₂
  · rw [Finset.mem_filter] at he
    have hv : v ∈ e.1 := (Finset.mem_filter.mp he.1).2
    let u : V := Sym2.Mem.other hv
    have he_eq : s(v, u) = e.1 := Sym2.other_spec hv
    have hvu : v ≠ u := by
      intro h_eq
      rw [h_eq] at he_eq
      exact e.2 (he_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hω : ω ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu⟩ = true := by
      convert he.2 using 2
      exact Subtype.ext he_eq
    refine ⟨u, (SimpleGraph.mem_neighborFinset _ v u).mpr
      ((edgeBoolEquiv_adj V ω v u).mpr ⟨hvu, hω⟩), Subtype.ext he_eq⟩

/-- In an $N$-node Erdős–Rényi random graph $G(N, p)$ with
$p = c / (N - 1)$, the degree of any vertex $v$ follows the binomial distribution
`erFiniteDegreeProb N c k` (Section I, Eq. 1). -/
theorem erdosRenyiMeasure_real_degree_eq {N : ℕ} (v : Fin N)
    (p : unitInterval) {c : ℝ} (hp : (p : ℝ) = c / ((N : ℝ) - 1)) (k : ℕ) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin N) p).real
      {G : SimpleGraph (Fin N) | @SimpleGraph.degree (Fin N) G v (Fintype.ofFinite _) = k} =
      erFiniteDegreeProb N c k := by
  classical
  rw [erdosRenyiMeasure_real_apply]
  have hpre : (edgeBoolEquiv (Fin N)) ⁻¹'
      {G : SimpleGraph (Fin N) | @SimpleGraph.degree (Fin N) G v (Fintype.ofFinite _) = k} =
      {ω : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Bool |
        ((incidentEdges v).filter fun e ↦ ω e = true).card = k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hdeg_eq :
        @SimpleGraph.degree (Fin N) (edgeBoolEquiv (Fin N) ω) v (Fintype.ofFinite _) =
          (edgeBoolEquiv (Fin N) ω).degree v := by
      congr 1
      exact Subsingleton.elim _ _
    rw [hdeg_eq, degree_edgeBoolEquiv_eq_card]
  rw [hpre, bernoulliHomMeasure_real_card_filter_eq, card_incidentEdges, Fintype.card_fin, hp,
    erFiniteDegreeProb_def]

private lemma tendsto_prod_range_one_sub_div (k : ℕ) :
    Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ))) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun M : ℕ ↦ 1 - (k : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    simpa [Finset.prod_range_succ] using ih.mul hstep

private lemma tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun M : ℕ ↦ (M.choose k : ℝ) / (M : ℝ) ^ k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hprod := tendsto_prod_range_one_sub_div k
  have hdiv_fac : Tendsto
      (fun M : ℕ ↦ (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ))) / (k.factorial : ℝ))
      atTop (𝓝 (1 / (k.factorial : ℝ))) :=
    hprod.div_const (k.factorial : ℝ)
  refine hdiv_fac.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hchoose_nat : M.choose k * k.factorial = M.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have hchoose : (M.choose k : ℝ) * (k.factorial : ℝ) = (M.descFactorial k : ℝ) := by
    exact_mod_cast hchoose_nat
  have hprod_eq : (∏ i ∈ Finset.range k, ((M - i : ℕ) : ℝ)) =
      (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) := by
    calc
      (∏ i ∈ Finset.range k, ((M - i : ℕ) : ℝ))
          = ∏ i ∈ Finset.range k, ((M : ℝ) * (1 - (i : ℝ) / (M : ℝ))) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hik : i ≤ M := by
              have := Finset.mem_range.mp hi
              omega
            rw [Nat.cast_sub hik]
            field_simp [hM0]
      _ = (∏ _i ∈ Finset.range k, (M : ℝ)) *
            ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) := Finset.prod_mul_distrib
      _ = (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) := by
            rw [Finset.prod_const, Finset.card_range]
  symm
  calc
    (M.choose k : ℝ) / (M : ℝ) ^ k
        = ((M.choose k : ℝ) * (k.factorial : ℝ)) / ((M : ℝ) ^ k * (k.factorial : ℝ)) := by
          rw [mul_div_mul_right _ _ hfac0]
    _ = (M.descFactorial k : ℝ) / ((M : ℝ) ^ k * (k.factorial : ℝ)) := by rw [hchoose]
    _ = ((M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ))) /
          ((M : ℝ) ^ k * (k.factorial : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hprod_eq]
    _ = (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ))) / (k.factorial : ℝ) := by
          rw [mul_div_mul_left _ _ (pow_ne_zero k hM0)]

private lemma tendsto_one_sub_div_pow_sub (c : ℝ) (d : ℕ) :
    Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ (M - d)) atTop (𝓝 (Real.exp (-c))) := by
  have hexp : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ M) atTop (𝓝 (Real.exp (-c))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-c)
  have htail : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ d) atTop (𝓝 1) := by
    have hbase : Tendsto (fun M : ℕ ↦ 1 - c / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hbase.pow d
  have hquot : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ M / (1 - c / (M : ℝ)) ^ d)
      atTop (𝓝 (Real.exp (-c) / 1)) :=
    hexp.div htail one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  have hne : ∀ᶠ M : ℕ in atTop, 1 - c / (M : ℝ) ≠ 0 := by
    have hbase : Tendsto (fun M : ℕ ↦ 1 - c / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    exact hbase.eventually_ne one_ne_zero
  filter_upwards [eventually_ge_atTop d, hne] with M hMd hbase0
  have hsplit : (1 - c / (M : ℝ)) ^ M = (1 - c / (M : ℝ)) ^ (M - d) * (1 - c / (M : ℝ)) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hMd]
  rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero d hbase0)]

/-- Convergence of the finite-$N$ binomial degree distribution to the Poisson degree distribution
$P(K = k) = e^{-c} c^k / k!$ as $N \to \infty$ (Section I, Eq. 1). -/
theorem tendsto_erFiniteDegreeProb_atTop (c : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ erFiniteDegreeProb N c k) atTop (𝓝 (erPoissonDegreeProb c k)) := by
  have hsub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
      fun b ↦ ⟨b + 1, by omega⟩
  have h1 : Tendsto (fun M : ℕ ↦ (M.choose k : ℝ) / (M : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) :=
    tendsto_choose_div_pow k
  have h2 : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ (M - k)) atTop (𝓝 (Real.exp (-c))) :=
    tendsto_one_sub_div_pow_sub c k
  have hprod : Tendsto
      (fun M : ℕ ↦ ((M.choose k : ℝ) / (M : ℝ) ^ k) * c ^ k * (1 - c / (M : ℝ)) ^ (M - k))
      atTop (𝓝 ((1 / (k.factorial : ℝ)) * c ^ k * Real.exp (-c))) :=
    (h1.mul tendsto_const_nhds).mul h2
  have hcomp := hprod.comp hsub
  have hlim : (1 / (k.factorial : ℝ)) * c ^ k * Real.exp (-c) = erPoissonDegreeProb c k := by
    rw [erPoissonDegreeProb_def]; ring
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  dsimp only [Function.comp_apply, erFiniteDegreeProb]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [hN1, div_pow, mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div]

/-! ### Section II: Finite-`N` Isolated Tree Components and Asymptotic Limits (Eqs. 2, 9, 31, 34) -/

private lemma bernoulliHomMeasure_real_true_and_false {ι : Type*} (p : unitInterval)
    {E₁ E₂ : Finset ι} (hdisj : Disjoint E₁ E₂) :
    (bernoulliHomMeasure ι p).real
      {ω : ι → Bool | (∀ e ∈ E₁, ω e = true) ∧ (∀ e ∈ E₂, ω e = false)} =
      (p : ℝ) ^ E₁.card * (1 - (p : ℝ)) ^ E₂.card := by
  let S₁ : Set ι := (E₁ : Set ι)
  let S₂ : Set ι := (E₂ : Set ι)
  have hSdisj : Disjoint S₁ S₂ := Finset.disjoint_coe.mpr hdisj
  have hm_pair : Measurable
      (fun ω : ι → Bool ↦ (S₁.domRestrict ω, S₂.domRestrict ω)) :=
    (Measurable.of_eval fun e ↦ measurable_pi_apply e.1).prodMk
      (Measurable.of_eval fun e ↦ measurable_pi_apply e.1)
  have hm_sing : MeasurableSet
      (({(fun _ : S₁ ↦ true, fun _ : S₂ ↦ false)} : Set ((S₁ → Bool) × (S₂ → Bool)))) := by
    simp
  have hpre : {ω : ι → Bool | (∀ e ∈ E₁, ω e = true) ∧ (∀ e ∈ E₂, ω e = false)} =
      (fun ω : ι → Bool ↦ (S₁.domRestrict ω, S₂.domRestrict ω)) ⁻¹'
        ({(fun _ : S₁ ↦ true, fun _ : S₂ ↦ false)} : Set ((S₁ → Bool) × (S₂ → Bool))) := by
    ext ω
    simp [S₁, S₂, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_pair hm_sing,
    map_pair_domRestrict_bernoulliProdMeasure _ hSdisj, ← Set.singleton_prod_singleton,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton]
  simp [S₁, S₂, Finset.prod_const]

private def cliquePairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ U

private lemma mem_cliquePairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) : e ∈ cliquePairs U ↔ ∀ v ∈ e.1, v ∈ U := by
  simp [cliquePairs]

private lemma card_cliquePairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    (cliquePairs U).card = U.card.choose 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_coe U, ← Sym2.card_subtype_not_diag (α := U)]
  let f : {e : Sym2 U // ¬ e.IsDiag} → cliquePairs U := fun e ↦
    ⟨⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he⟩,
      (mem_cliquePairs U _).mpr fun v hv ↦ by
        rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
        exact w.2⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective
      (congrArg (fun x : cliquePairs U ↦ x.1.1) h))
  · rintro ⟨⟨e, he⟩, hmem⟩
    have hU : ∀ v ∈ e, v ∈ U := (mem_cliquePairs U _).mp hmem
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    change ¬ (s(u, v)).IsDiag at he
    have hu : u ∈ U := hU u (Sym2.mem_mk_left u v)
    have hv : v ∈ U := hU v (Sym2.mem_mk_right u v)
    have hne : (⟨u, hu⟩ : U) ≠ ⟨v, hv⟩ := fun h ↦
      Sym2.mk_isDiag_iff.not.mp he (congrArg Subtype.val h)
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr hne⟩, Subtype.ext (Subtype.ext rfl)⟩

private def cutPairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} :=
  Finset.univ.filter fun e ↦ (∃ u ∈ U, u ∈ e.1) ∧ (∃ w ∉ U, w ∈ e.1)

private lemma mem_cutPairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e ∈ cutPairs U ↔ (∃ u ∈ U, u ∈ e.1) ∧ (∃ w ∉ U, w ∈ e.1) := by
  simp [cutPairs]

private lemma card_cutPairs {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    (cutPairs U).card = U.card * (Fintype.card V - U.card) := by
  have hbij : (cutPairs U).card = (U ×ˢ (Finset.univ \ U)).card := by
    refine Finset.card_bij
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (he : e ∈ cutPairs U) ↦
        let hu := ((mem_cutPairs U e).mp he).1.choose
        (hu, Sym2.Mem.other ((mem_cutPairs U e).mp he).1.choose_spec.2))
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨⟨_, _, _⟩, ⟨w₀, hw₀U, hw₀e⟩⟩ := (mem_cutPairs U e).mp he
      have huU : ((mem_cutPairs U e).mp he).1.choose ∈ U :=
        ((mem_cutPairs U e).mp he).1.choose_spec.1
      have hue : ((mem_cutPairs U e).mp he).1.choose ∈ e.1 :=
        ((mem_cutPairs U e).mp he).1.choose_spec.2
      have he_eq : s(((mem_cutPairs U e).mp he).1.choose, Sym2.Mem.other hue) = e.1 :=
        Sym2.other_spec hue
      have hw_mem : w₀ ∈ s(((mem_cutPairs U e).mp he).1.choose, Sym2.Mem.other hue) := by
        rw [he_eq]; exact hw₀e
      have hw_eq : Sym2.Mem.other hue = w₀ := by
        rcases Sym2.mem_iff.mp hw_mem with rfl | h2
        · exact absurd huU hw₀U
        · exact h2.symm
      rw [Finset.mem_product, Finset.mem_sdiff]
      exact ⟨huU, Finset.mem_univ _, hw_eq ▸ hw₀U⟩
    · have hue₁ := ((mem_cutPairs U e₁).mp he₁).1.choose_spec.2
      have hue₂ := ((mem_cutPairs U e₂).mp he₂).1.choose_spec.2
      have h1 : ((mem_cutPairs U e₁).mp he₁).1.choose =
          ((mem_cutPairs U e₂).mp he₂).1.choose := congrArg Prod.fst h
      have h2 : Sym2.Mem.other hue₁ = Sym2.Mem.other hue₂ := congrArg Prod.snd h
      have hpair : (⟨((mem_cutPairs U e₁).mp he₁).1.choose, Sym2.Mem.other hue₁⟩ : V × V) =
          ⟨((mem_cutPairs U e₂).mp he₂).1.choose, Sym2.Mem.other hue₂⟩ :=
        Prod.ext h1 h2
      apply Subtype.ext
      calc
        e₁.1 = s(((mem_cutPairs U e₁).mp he₁).1.choose, Sym2.Mem.other hue₁) :=
          (Sym2.other_spec hue₁).symm
        _ = s(((mem_cutPairs U e₂).mp he₂).1.choose, Sym2.Mem.other hue₂) :=
          congrArg (fun q : V × V ↦ s(q.1, q.2)) hpair
        _ = e₂.1 := Sym2.other_spec hue₂
    · rw [Finset.mem_product, Finset.mem_sdiff] at hp
      have huw : p.1 ≠ p.2 := fun h_eq ↦ hp.2.2 (h_eq ▸ hp.1)
      let e : {e : Sym2 V // ¬ e.IsDiag} :=
        ⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr huw⟩
      have he_mem : e ∈ cutPairs U := (mem_cutPairs U e).mpr
        ⟨⟨p.1, hp.1, Sym2.mem_mk_left p.1 p.2⟩, ⟨p.2, hp.2.2, Sym2.mem_mk_right p.1 p.2⟩⟩
      refine ⟨e, he_mem, ?_⟩
      have huU := ((mem_cutPairs U e).mp he_mem).1.choose_spec.1
      have hue := ((mem_cutPairs U e).mp he_mem).1.choose_spec.2
      have hu_eq : ((mem_cutPairs U e).mp he_mem).1.choose = p.1 := by
        rcases Sym2.mem_iff.mp hue with h1 | h2
        · exact h1
        · exact absurd (h2 ▸ huU) hp.2.2
      have hspec : s(((mem_cutPairs U e).mp he_mem).1.choose, Sym2.Mem.other hue) = s(p.1, p.2) :=
        Sym2.other_spec hue
      have hw_mem : Sym2.Mem.other hue ∈ s(p.1, p.2) := by
        rw [← hspec]
        exact Sym2.mem_mk_right _ _
      have hw_eq : Sym2.Mem.other hue = p.2 := by
        rcases Sym2.mem_iff.mp hw_mem with h1 | h2
        · have hother_notU : Sym2.Mem.other hue ∉ U := by
            intro hmemU
            have hsub : ∀ z ∈ e.1, z ∈ U := by
              dsimp only [e]
              rw [← hspec]
              intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact huU
              · exact hmemU
            exact hp.2.2 (hsub p.2 (Sym2.mem_mk_right p.1 p.2))
          exact absurd (h1 ▸ hp.1) hother_notU
        · exact h2
      exact Prod.ext hu_eq hw_eq
  rw [hbij, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ U),
    Finset.card_univ]

private lemma disjoint_cliquePairs_cutPairs {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) : Disjoint (cliquePairs U) (cutPairs U) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨_, w, hwU, hwe⟩ := (mem_cutPairs U e).mp he2
  exact hwU ((mem_cliquePairs U e).mp he1 w hwe)

/-- Exact probability $p^{s - 1} (1 - p)^{\binom{s}{2} - (s - 1)} (1 - p)^{s (N - s)}$ that a
prescribed subset $U$ of $s$ vertices in an $N$-node Erdős–Rényi network $G(N, p)$ carries a
fixed labeled tree $T$ on $U$ isolated from all vertices outside $U$ (Section II, Eq. 31). -/
theorem erdosRenyiMeasure_real_labeledTreeComponent {N s : ℕ} (p : unitInterval)
    (U : Finset (Fin N)) (hs : U.card = s) (T : SimpleGraph U) (hT : T.IsTree) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin N) p).real
      {G : SimpleGraph (Fin N) |
        (∀ u v : U, G.Adj u.1 v.1 ↔ T.Adj u v) ∧
        (∀ u ∈ U, ∀ w ∉ U, ¬ G.Adj u w)} =
      (p : ℝ) ^ (s - 1) * (1 - (p : ℝ)) ^ (s.choose 2 - (s - 1)) *
        (1 - (p : ℝ)) ^ (s * (N - s)) := by
  classical
  let emb : Sym2 U → Sym2 (Fin N) := Sym2.map Subtype.val
  let E_tree : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
    (cliquePairs U).filter fun e ↦ ∃ e₀ ∈ T.edgeFinset, emb e₀ = e.1
  let E_nonedge : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} := (cliquePairs U) \ E_tree
  let E_cut : Finset {e : Sym2 (Fin N) // ¬ e.IsDiag} := cutPairs U
  have hE_tree_card : E_tree.card = s - 1 := by
    have hbij : E_tree.card = T.edgeFinset.card := by
      refine Finset.card_bij
        (fun (e : {e : Sym2 (Fin N) // ¬ e.IsDiag}) (he : e ∈ E_tree) ↦
          (Finset.mem_filter.mp he).2.choose)
        (fun e he ↦ (Finset.mem_filter.mp he).2.choose_spec.1)
        (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₀ he₀ ↦ ?_)
      · apply Subtype.ext
        calc
          e₁.1 = emb (Finset.mem_filter.mp he₁).2.choose :=
            ((Finset.mem_filter.mp he₁).2.choose_spec.2).symm
          _ = emb (Finset.mem_filter.mp he₂).2.choose := by rw [h]
          _ = e₂.1 := (Finset.mem_filter.mp he₂).2.choose_spec.2
      · have hnotdiag : ¬ (emb e₀).IsDiag := by
          induction e₀ using Sym2.ind with
          | _ u v =>
            have hadj : T.Adj u v := T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he₀)
            simpa [emb, Sym2.mk_isDiag_iff, Subtype.val_inj] using T.ne_of_adj hadj
        let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} := ⟨emb e₀, hnotdiag⟩
        have he_mem : e ∈ E_tree := Finset.mem_filter.mpr
          ⟨(mem_cliquePairs U e).mpr fun v hv ↦ by
            rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
            exact w.2, ⟨e₀, he₀, rfl⟩⟩
        refine ⟨e, he_mem, ?_⟩
        exact Sym2.map.injective Subtype.val_injective
          ((Finset.mem_filter.mp he_mem).2.choose_spec.2)
    have htree_edges : T.edgeFinset.card + 1 = Fintype.card U := hT.card_edgeFinset
    rw [Fintype.card_coe, hs] at htree_edges
    omega
  have hE_nonedge_card : E_nonedge.card = s.choose 2 - (s - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_cliquePairs, hs, hE_tree_card]
  have hE_cut_card : E_cut.card = s * (N - s) := by
    rw [card_cutPairs, Fintype.card_fin, hs]
  have hdisj : Disjoint E_tree (E_nonedge ∪ E_cut) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    exact Disjoint.mono_left (Finset.filter_subset _ _) (disjoint_cliquePairs_cutPairs U)
  have hdisj_nc : Disjoint E_nonedge E_cut :=
    Disjoint.mono_left Finset.sdiff_subset (disjoint_cliquePairs_cutPairs U)
  rw [erdosRenyiMeasure_real_apply]
  have hpre : (edgeBoolEquiv (Fin N)) ⁻¹'
      {G : SimpleGraph (Fin N) |
        (∀ u v : U, G.Adj u.1 v.1 ↔ T.Adj u v) ∧
        (∀ u ∈ U, ∀ w ∉ U, ¬ G.Adj u w)} =
      {ω : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Bool |
        (∀ e ∈ E_tree, ω e = true) ∧ (∀ e ∈ E_nonedge ∪ E_cut, ω e = false)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h_in, h_out⟩
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · obtain ⟨e₀, he₀, heq⟩ := (Finset.mem_filter.mp he).2
        induction e₀ using Sym2.ind with
        | _ u v =>
          have hadj : (edgeBoolEquiv (Fin N) ω).Adj u.1 v.1 :=
            (h_in u v).mpr (T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he₀))
          obtain ⟨_, hω⟩ := (edgeBoolEquiv_adj (Fin N) ω u.1 v.1).mp hadj
          convert hω using 2
          exact Subtype.ext heq.symm
      · rcases he with he_ne | he_cut
        · rw [Finset.mem_sdiff] at he_ne
          have hclique := (mem_cliquePairs U e).mp he_ne.1
          rcases e with ⟨e, hnd⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
            have ha : a ∈ U := hclique a (Sym2.mem_mk_left a b)
            have hb : b ∈ U := hclique b (Sym2.mem_mk_right a b)
            rw [Bool.eq_false_iff]
            intro hω
            have hadj : (edgeBoolEquiv (Fin N) ω).Adj a b :=
              (edgeBoolEquiv_adj (Fin N) ω a b).mpr ⟨hab, hω⟩
            have hTadj : T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := (h_in ⟨a, ha⟩ ⟨b, hb⟩).mp hadj
            apply he_ne.2
            exact Finset.mem_filter.mpr ⟨he_ne.1,
              ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr hTadj, rfl⟩⟩
        · obtain ⟨⟨u, huU, hue⟩, ⟨w, hwU, hwe⟩⟩ := (mem_cutPairs U e).mp he_cut
          have huw : u ≠ w := fun h_eq ↦ hwU (h_eq ▸ huU)
          have he_eq : s(u, w) = e.1 := by
            have hspec : s(u, Sym2.Mem.other hue) = e.1 := Sym2.other_spec hue
            have hw_mem : w ∈ s(u, Sym2.Mem.other hue) := by rw [hspec]; exact hwe
            rcases Sym2.mem_iff.mp hw_mem with rfl | h2
            · exact absurd huU hwU
            · rwa [← h2] at hspec
          rw [Bool.eq_false_iff]
          intro hω
          apply h_out u huU w hwU
          refine (edgeBoolEquiv_adj (Fin N) ω u w).mpr ⟨huw, ?_⟩
          convert hω using 2
          exact Subtype.ext he_eq
    · rintro ⟨h_true, h_false⟩
      refine ⟨fun u v ↦ ?_, fun u hu w hw hadj ↦ ?_⟩
      · constructor
        · intro hadj
          obtain ⟨huv, hω⟩ := (edgeBoolEquiv_adj (Fin N) ω u.1 v.1).mp hadj
          by_contra hnotT
          let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
            ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩
          have he_clique : e ∈ cliquePairs U := (mem_cliquePairs U e).mpr fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact u.2
            · exact v.2
          have he_not_tree : e ∉ E_tree := by
            intro hmem
            obtain ⟨e₀, he₀, heq⟩ := (Finset.mem_filter.mp hmem).2
            have he₀_eq : e₀ = s(u, v) :=
              Sym2.map.injective Subtype.val_injective heq
            rw [he₀_eq, SimpleGraph.mem_edgeFinset] at he₀
            exact hnotT he₀
          have hfalse := h_false e (Or.inl (Finset.mem_sdiff.mpr ⟨he_clique, he_not_tree⟩))
          rw [hω] at hfalse
          cases hfalse
        · intro hTadj
          have huv' : u ≠ v := T.ne_of_adj hTadj
          have huv : u.1 ≠ v.1 := fun h_eq ↦ huv' (Subtype.ext h_eq)
          let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
            ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr huv⟩
          have he_tree : e ∈ E_tree := Finset.mem_filter.mpr
            ⟨(mem_cliquePairs U e).mpr fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact u.2
              · exact v.2,
              ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hTadj, rfl⟩⟩
          exact (edgeBoolEquiv_adj (Fin N) ω u.1 v.1).mpr ⟨huv, h_true e he_tree⟩
      · obtain ⟨huw, hω⟩ := (edgeBoolEquiv_adj (Fin N) ω u w).mp hadj
        let e : {e : Sym2 (Fin N) // ¬ e.IsDiag} :=
          ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr huw⟩
        have he_cut : e ∈ E_cut := (mem_cutPairs U e).mpr
          ⟨⟨u, hu, Sym2.mem_mk_left u w⟩, ⟨w, hw, Sym2.mem_mk_right u w⟩⟩
        have hfalse := h_false e (Or.inr he_cut)
        rw [hω] at hfalse
        cases hfalse
  rw [hpre, bernoulliHomMeasure_real_true_and_false p hdisj,
    Finset.card_union_of_disjoint hdisj_nc, hE_tree_card, hE_nonedge_card, hE_cut_card, pow_add]
  ring

/-- Finite-network expected number of isolated tree components of size $s$ in an $N$-node
Erdős–Rényi network with mean degree $c = (N - 1) p$, obtained by multiplying the
$\binom{N}{s}$ vertex subsets, Cayley's $s^{s - 2}$ labeled trees, and the isolated tree
probability $p^{s - 1} (1 - p)^{\binom{s}{2} - (s - 1) + s(N - s)}$ (Eqs. 31 and 34). -/
@[expose] noncomputable def finiteExpectedTreeCountOfSize (N : ℕ) (c : ℝ) (s : ℕ) : ℝ :=
  (N.choose s : ℝ) * (s : ℝ) ^ (s - 2) * (c / ((N : ℝ) - 1)) ^ (s - 1) *
    (1 - c / ((N : ℝ) - 1)) ^ (s.choose 2 - (s - 1) + s * (N - s))

/-- Definitional unfolding of `finiteExpectedTreeCountOfSize`. -/
theorem finiteExpectedTreeCountOfSize_def (N : ℕ) (c : ℝ) (s : ℕ) :
    finiteExpectedTreeCountOfSize N c s =
      (N.choose s : ℝ) * (s : ℝ) ^ (s - 2) * (c / ((N : ℝ) - 1)) ^ (s - 1) *
        (1 - c / ((N : ℝ) - 1)) ^ (s.choose 2 - (s - 1) + s * (N - s)) := rfl

private lemma choose_two_le_mul_sub_one (s : ℕ) : s.choose 2 ≤ s * (s - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.div_le_self _ 2

private lemma isolated_tree_exponent_eq {N s : ℕ} (hs : 1 ≤ s) (hN : s + 1 ≤ N) :
    s.choose 2 - (s - 1) + s * (N - s) =
      s * (N - 1) - (s * (s - 1) - (s.choose 2 - (s - 1))) := by
  have ha : s.choose 2 - (s - 1) ≤ s * (s - 1) :=
    le_trans (Nat.sub_le _ _) (choose_two_le_mul_sub_one s)
  have hNs : N - s = (N - 1) - (s - 1) := by omega
  have hsN : s * (s - 1) ≤ s * (N - 1) := Nat.mul_le_mul_left s (by omega)
  rw [hNs, Nat.mul_sub]
  omega

private lemma tendsto_isolated_tree_decay (c : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto
      (fun N : ℕ ↦ (1 - c / ((N : ℝ) - 1)) ^ (s.choose 2 - (s - 1) + s * (N - s)))
      atTop (𝓝 (Real.exp (-c * (s : ℝ)))) := by
  let d : ℕ := s * (s - 1) - (s.choose 2 - (s - 1))
  have hexp1 : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ M) atTop (𝓝 (Real.exp (-c))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-c)
  have hexps : Tendsto (fun M : ℕ ↦ ((1 - c / (M : ℝ)) ^ M) ^ s) atTop
      (𝓝 ((Real.exp (-c)) ^ s)) :=
    hexp1.pow s
  have htail : Tendsto (fun M : ℕ ↦ (1 - c / (M : ℝ)) ^ d) atTop (𝓝 1) := by
    have hbase : Tendsto (fun M : ℕ ↦ 1 - c / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hbase.pow d
  have hquot : Tendsto (fun M : ℕ ↦ ((1 - c / (M : ℝ)) ^ M) ^ s / (1 - c / (M : ℝ)) ^ d)
      atTop (𝓝 ((Real.exp (-c)) ^ s / 1)) :=
    hexps.div htail one_ne_zero
  have hlim : (Real.exp (-c)) ^ s / 1 = Real.exp (-c * (s : ℝ)) := by
    rw [div_one, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hlim] at hquot
  have hsub : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
      fun b ↦ ⟨b + 1, by omega⟩
  have hcomp := hquot.comp hsub
  refine hcomp.congr' ?_
  have hne : ∀ᶠ N : ℕ in atTop, 1 - c / ((N : ℝ) - 1) ≠ 0 := by
    have hbase : Tendsto (fun N : ℕ ↦ 1 - c / ((N : ℝ) - 1)) atTop (𝓝 1) := by
      have hsub_r : Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun N : ℕ ↦ c / ((N : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub_r
      simpa using tendsto_const_nhds.sub hdiv
    exact hbase.eventually_ne one_ne_zero
  filter_upwards [eventually_ge_atTop (s + d + 2), hne] with N hN hbase0
  dsimp only [Function.comp_apply]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
  rw [hN1, isolated_tree_exponent_eq hs (by omega), ← pow_mul, mul_comm s (N - 1)]
  have hd_le : d ≤ (N - 1) * s := by
    have hs1 : d * 1 ≤ (N - 1) * s := Nat.mul_le_mul (by omega) hs
    omega
  have hsplit : (1 - c / ((N : ℝ) - 1)) ^ ((N - 1) * s) =
      (1 - c / ((N : ℝ) - 1)) ^ ((N - 1) * s - d) * (1 - c / ((N : ℝ) - 1)) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le]
  rw [hsplit, mul_div_cancel_right₀ _ (pow_ne_zero d hbase0)]

/-- Asymptotic convergence of the normalized expected number of isolated tree components of size
$s \ge 1$ to $s^{s - 2} c^{s - 1} e^{-c s} / s!$ as $N \to \infty$ (Eq. 34). -/
theorem tendsto_finiteExpectedTreeCountOfSize_div_N (c : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ finiteExpectedTreeCountOfSize N c s / (N : ℝ)) atTop
      (𝓝 ((s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ))) := by
  have hchoose : Tendsto (fun N : ℕ ↦ (N.choose s : ℝ) / (N : ℝ) ^ s) atTop
      (𝓝 (1 / (s.factorial : ℝ))) :=
    tendsto_choose_div_pow s
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) - 1)) ^ (s - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
      have hsub_r : Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsub_r
      have hadd : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / ((N : ℝ) - 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add hdiv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      field_simp [hN1]
      ring
    simpa using hbase.pow (s - 1)
  have hdecay := tendsto_isolated_tree_decay c hs
  have hprod : Tendsto
      (fun N : ℕ ↦
        ((N.choose s : ℝ) / (N : ℝ) ^ s) * ((s : ℝ) ^ (s - 2) * c ^ (s - 1)) *
          ((N : ℝ) / ((N : ℝ) - 1)) ^ (s - 1) *
          (1 - c / ((N : ℝ) - 1)) ^ (s.choose 2 - (s - 1) + s * (N - s)))
      atTop
      (𝓝 ((1 / (s.factorial : ℝ)) * ((s : ℝ) ^ (s - 2) * c ^ (s - 1)) * 1 *
        Real.exp (-c * (s : ℝ)))) :=
    (((hchoose.mul tendsto_const_nhds).mul hratio).mul hdecay)
  have hlim :
      (1 / (s.factorial : ℝ)) * ((s : ℝ) ^ (s - 2) * c ^ (s - 1)) * 1 *
        Real.exp (-c * (s : ℝ)) =
      (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ) := by
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (s + 2)] with N hN
  rw [finiteExpectedTreeCountOfSize_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
    linarith
  have hpowN : (N : ℝ) ^ s = (N : ℝ) * (N : ℝ) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  rw [hpowN, div_pow, div_pow]
  field_simp [hN0, hN1]

/-- Normalized finite-$N$ expected tree count converges to `erExpectedTreeCountOfSize 1 c s`
for $s \ge 1$ (Eq. 34). -/
theorem tendsto_finiteExpectedTreeCountOfSize_div_N_eq_erExpectedTreeCountOfSize (c : ℝ)
    {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ finiteExpectedTreeCountOfSize N c s / (N : ℝ)) atTop
      (𝓝 (erExpectedTreeCountOfSize 1 c s)) := by
  have h := tendsto_finiteExpectedTreeCountOfSize_div_N c hs
  have hs0 : s ≠ 0 := by omega
  have heq :
      (s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ) =
        erExpectedTreeCountOfSize 1 c s := by
    rw [erExpectedTreeCountOfSize_def]
    simp [hs0]
  rwa [heq] at h

/-- Asymptotic convergence of the fraction $N_T^{(N)}(s) / N_T$ of isolated tree components of
size $s \ge 1$ to the subcritical tree-size distribution $P(S = s)$ for $0 < c < 1$
(Eq. 2). -/
theorem tendsto_finiteTreeSizeFraction {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ finiteExpectedTreeCountOfSize N c s / erExpectedTreeCount (N : ℝ) c)
      atTop (𝓝 (erTreeSizeProb c s)) := by
  have h1c2 : 1 - c / 2 ≠ 0 := by linarith
  have h2c : 2 - c ≠ 0 := by linarith
  have hdiv := (tendsto_finiteExpectedTreeCountOfSize_div_N c hs).div_const (1 - c / 2)
  have hs0 : s ≠ 0 := by omega
  have hlim :
      ((s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ)) /
        (1 - c / 2) = erTreeSizeProb c s := by
    rw [erTreeSizeProb_def]
    simp only [hs0, ↓reduceIte, hc0.ne']
    have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    field_simp [h1c2, h2c, hfac]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [erExpectedTreeCount_def]
  field_simp [hN0, h1c2]

/-- Asymptotic pair connection density identity
$\sum_{s=0}^{\infty} \binom{s}{2} (N_T(s) / N) = \frac{c}{2(1 - c)} = \frac{1}{2} N P(L < \infty)$
for $0 < c < 1$ (Eq. 9). -/
theorem asymptotic_pairConnProb_mul_N {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∑' s : ℕ, (s.choose 2 : ℝ) *
      ((s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ)) =
      erConnProb 1 c / 2 := by
  have hterm :
      (fun s : ℕ ↦ (s.choose 2 : ℝ) *
        ((s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ))) =
      (fun s : ℕ ↦ (1 - c / 2) * ((s.choose 2 : ℝ) * erTreeSizeProb c s)) := by
    ext s
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [erTreeSizeProb_def]
      simp only [hs0, ↓reduceIte, hc0.ne']
      have h2c : 2 - c ≠ 0 := by linarith
      have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      field_simp [h2c, hfac]
  rw [hterm, tsum_mul_left, tsum_choose_two_erTreeSizeProb hc0.le hc1,
    erExpectedTreePairs_def, erConnProb_def]
  simp only [Nat.cast_one]
  have h1c : 1 - c ≠ 0 := by linarith
  have h2c : 2 - c ≠ 0 := by linarith
  field_simp [h1c, h2c]

/-- Pair connection probability $P(L < \infty) = \frac{2}{N} \sum_{s=0}^{\infty} \binom{s}{2}
(N_T(s) / N) = \frac{c}{(1 - c) N}$ in an $N$-node subcritical Erdős–Rényi network for
$0 < c < 1$ and $N \ge 1$ (Eq. 9). -/
theorem asymptotic_pairConnProb_eq_erConnProb {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ((2 : ℝ) / (N : ℝ)) * ∑' s : ℕ, (s.choose 2 : ℝ) * erExpectedTreeCountOfSize 1 c s =
      erConnProb N c := by
  have hterm :
      (fun s : ℕ ↦ (s.choose 2 : ℝ) * erExpectedTreeCountOfSize 1 c s) =
      (fun s : ℕ ↦ (s.choose 2 : ℝ) *
        ((s : ℝ) ^ (s - 2) * c ^ (s - 1) * Real.exp (-c * (s : ℝ)) / (s.factorial : ℝ))) := by
    ext s
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [erExpectedTreeCountOfSize_def]
      simp [hs0]
  rw [hterm, asymptotic_pairConnProb_mul_N hc0 hc1, erConnProb_def, erConnProb_def]
  simp only [Nat.cast_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1c : 1 - c ≠ 0 := by linarith
  field_simp [hN0, h1c]

end Papers.arxiv_2310_01591
