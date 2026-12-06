module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs
public import Papers.arxiv_2312_03563.MaxDegree
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# External Common-Neighbor Interval Bounds (Lemma 7(a))

This module establishes the union-bound estimate for external common neighbors $a_{k, S}$ in
$G_{n, c/n}$ and proves Lemma 7(a) (interval bound $\sum_{k=k_1}^{k_2} a_{k, S}
\le (1 + \varepsilon)|S|/k_1$) in Lean with standard axioms.

## Main declarations

- `extCommonNbrCount_eq_card_filter`, `degIn_le_card`, `exp_one_le_four`,
  `exp_mul_c_div_k_pow_le_exp`, `probReal_exists_subset_extCommonNbr_ge_le`: external-star
  probability union bound and combinatorial characterizations of $a_{k, S}$ and $d_S(v)$.
- `tendsto_log_pow_div_rpow_zero`, `eventually_log_sq_div_n_le_rpow`,
  `eventually_half_pow_log_sq_le_rpow`, `eventually_log_div_log_log_sq_le_eps_fkLower`,
  `tendsto_kZeroParam_atTop`, `tendsto_sZeroThreshold_div_n_zero`: asymptotic bounds for
  `kZeroParam`, `sZeroThreshold`, and $\varepsilon(n) \cdot \mathrm{friezeKaronskiLower}(n)$.
- `holdsWhp_sum_extCommonNbrCount_interval_le`: Lemma 7(a), uniform w.h.p.
  interval bound $\sum_{k=k_1}^{k_2} a_{k, S} \le (1 + \varepsilon)|S| / k_1$ for
  $k_0 < k_1 \le k_2 \le \lfloor \varepsilon \Delta \rfloor$ and $|S| \le s_0$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (Lemma 7, lines 595–600) and Section 3.4 (Proof of Lemma 7, part (a), lines
  679–709): `holdsWhp_sum_extCommonNbrCount_interval_le`.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Combinatorial, Analytic, and External-Star Union-Bound Helpers -/

private lemma degIn_eq_card_filter {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidablePred fun u ↦ G.Adj v u] :
    degIn G S v = (S.filter fun u ↦ G.Adj v u).card := by
  rw [degIn_eq_ncard_inter, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [and_comm]

/-- Filter-cardinality expression for `extCommonNbrCount G S k`. -/
theorem extCommonNbrCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    extCommonNbrCount G S k = ((Finset.univ \ S).filter fun v ↦ degIn G S v = k).card := by
  rw [extCommonNbrCount_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- The $G$-degree of any vertex inside a finite subset `S` is at most `S.card`. -/
theorem degIn_le_card {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v ≤ S.card := by
  classical
  rw [degIn_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Elementary upper bound $e \le 4$ from $1/2 \le e^{-1/2}$. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    calc Real.exp (1 / 2 : ℝ) = (Real.exp (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ = 2 := by norm_num
  calc Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h12 2
    _ = 4 := by norm_num

/-- Exponential bound $(e c / k)^k \le e^c$ for $c > 0$ and $1 \le k$. -/
theorem exp_mul_c_div_k_pow_le_exp {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    (Real.exp 1 * c / (k : ℝ)) ^ k ≤ Real.exp c := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog : Real.log (Real.exp 1 * c / (k : ℝ)) ≤ c / (k : ℝ) := by
    rw [Real.log_div (by positivity) hkpos.ne', Real.log_mul (Real.exp_pos 1).ne' hc.ne',
      Real.log_exp]
    have hck := Real.log_le_sub_one_of_pos (div_pos hc hkpos)
    rw [Real.log_div hc.ne' hkpos.ne'] at hck
    linarith
  have hmul : (k : ℝ) * Real.log (Real.exp 1 * c / (k : ℝ)) ≤ c := by
    calc (k : ℝ) * Real.log (Real.exp 1 * c / (k : ℝ)) ≤ (k : ℝ) * (c / (k : ℝ)) := by gcongr
      _ = c := mul_div_cancel₀ c hkpos.ne'
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hmul)

private lemma one_add_inv_pow_le_exp {k : ℕ} (hk : 0 < k) :
    (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))
  rw [show ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) by push_cast; field_simp [hkpos.ne']]
  calc (1 + 1 / (k : ℝ)) ^ k
      ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hkpos.ne']

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [inv_le_one_iff₀, Real.one_le_exp zero_le_one]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hpow := one_add_inv_pow_le_exp (Nat.pos_of_ne_zero hk)
      have heq : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k =
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp [hkpos.ne']
      have hmul : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [pow_succ, mul_comm _ (((k + 1 : ℕ) : ℝ) / Real.exp 1), heq]
        calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) *
              ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k)
            ≤ (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
              rw [← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos 1).ne']
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact hmul.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma choose_le_mul_exp_div_pow (m k : ℕ) :
    (m.choose k : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      exact_mod_cast (by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m k : m.choose k * Nat.factorial k ≤ m ^ k)
    refine h1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_div_exp_le_factorial k)).trans_eq ?_)
    rw [div_pow, div_pow, mul_pow]
    field_simp [hkpos.ne', (Real.exp_pos 1).ne']

private lemma binomialRandom_real_forall_edge {V : Type*} [Countable V] (p : unitInterval)
    (E : Finset (Sym2 V)) (hD : ∀ e ∈ E, ¬e.IsDiag) :
    (G(V, p)).real {G : SimpleGraph V | ∀ e ∈ E, e ∈ G.edgeSet} = (p : ℝ) ^ E.card := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hE : H.edgeSet = (E : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he ↦ hD e (Finset.mem_coe.mp he)).sdiff_eq_left
  have hset : {G : SimpleGraph V | ∀ e ∈ E, e ∈ G.edgeSet} = {G : SimpleGraph V | H ≤ G} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← SimpleGraph.edgeSet_subset_edgeSet, hE,
      Set.subset_def, Finset.mem_coe]
  rw [hset, SimpleGraph.binomialRandom_real_le p (hE ▸ E.finite_toSet), hE, Set.ncard_coe_finset]

/-- Union bound on the probability in $G_{n, c/n}$ that some `s`-subset `S` has at least `t`
external vertices with at least `k` neighbors inside `S`. -/
theorem probReal_exists_subset_extCommonNbr_ge_le {c : ℝ} (hc : 0 < c) {n s k t : ℕ}
    (hp : (sparseProb c n : ℝ) = c / (n : ℝ)) :
    (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        ∃ S : Finset (Fin n), S.card = s ∧
          t ≤ ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card} ≤
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * ((n : ℝ) * Real.exp 1 / (t : ℝ)) ^ t *
        ((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ (k * t) := by
  classical
  let starEdges (S : Finset (Fin n)) (U : Finset (Fin n)) (T : U → Finset (Fin n)) :
      Finset (Sym2 (Fin n)) :=
    Finset.univ.biUnion fun v : U ↦ (T v).image fun u ↦ s(v.1, u)
  have hcov : {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = s ∧
        t ≤ ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ⋃ U ∈ (Finset.univ \ S).powersetCard t,
          ⋃ T ∈ Fintype.piFinset (fun _ : U ↦ S.powersetCard k),
            {G : SimpleGraph (Fin n) | ∀ e ∈ starEdges S U T, e ∈ G.edgeSet} := by
    intro G hG
    obtain ⟨S, hSc, hUcard⟩ := hG
    obtain ⟨U, hUsub, hUc⟩ := Finset.exists_subset_card_eq hUcard
    have hU_mem : U ∈ (Finset.univ \ S).powersetCard t := Finset.mem_powersetCard.mpr
      ⟨fun v hv ↦ (Finset.mem_filter.mp (hUsub hv)).1, hUc⟩
    have hT_ex : ∀ v : U, ∃ Tv ∈ S.powersetCard k, ∀ u ∈ Tv, G.Adj v.1 u := fun v ↦ by
      have hv_deg : k ≤ (S.filter fun u ↦ G.Adj v.1 u).card := by
        rw [← degIn_eq_card_filter]
        exact (Finset.mem_filter.mp (hUsub v.2)).2
      obtain ⟨Tv, hTvsub, hTvc⟩ := Finset.exists_subset_card_eq hv_deg
      exact ⟨Tv, Finset.mem_powersetCard.mpr
        ⟨fun u hu ↦ (Finset.mem_filter.mp (hTvsub hu)).1, hTvc⟩,
        fun u hu ↦ (Finset.mem_filter.mp (hTvsub hu)).2⟩
    choose T hT_mem hT_adj using hT_ex
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩)
      (Set.mem_biUnion hU_mem (Set.mem_biUnion (Fintype.mem_piFinset.mpr hT_mem) ?_))
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨v, -, hev⟩ := he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hev
    exact hT_adj v u hu
  have hsingle : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∀ U ∈ (Finset.univ \ S).powersetCard t,
      ∀ T ∈ Fintype.piFinset (fun _ : U ↦ S.powersetCard k),
        (sparseGnp c n).real {G : SimpleGraph (Fin n) | ∀ e ∈ starEdges S U T, e ∈ G.edgeSet} =
          (c / (n : ℝ)) ^ (k * t) := by
    intro S _ U hU T hT
    have hUsub : U ⊆ Finset.univ \ S := (Finset.mem_powersetCard.mp hU).1
    have hUc : U.card = t := (Finset.mem_powersetCard.mp hU).2
    have hTmem : ∀ v : U, T v ⊆ S ∧ (T v).card = k := fun v ↦
      Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hT v)
    have hD : ∀ e ∈ starEdges S U T, ¬e.IsDiag := fun e he hdg ↦ by
      rw [Finset.mem_biUnion] at he
      obtain ⟨v, -, hev⟩ := he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hev
      have hv_not : v.1 ∉ S := (Finset.mem_sdiff.mp (hUsub v.2)).2
      exact hv_not ((Sym2.mk_isDiag_iff.mp hdg) ▸ (hTmem v).1 hu)
    have hcard : (starEdges S U T).card = k * t := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset U) : Set U)
          (fun v : U ↦ (T v).image fun u ↦ s(v.1, u)) := fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp he₂
          have hv₁_not : v₁.1 ∉ S := (Finset.mem_sdiff.mp (hUsub v₁.2)).2
          rcases Sym2.eq_iff.mp heq with ⟨hv, _⟩ | ⟨_, huv⟩
          · exact hne (Subtype.ext hv.symm)
          · exact hv₁_not (huv ▸ (hTmem v₂).1 hu₂)
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ v : U, ((T v).image fun u ↦ s(v.1, u)).card = k := fun v ↦ by
        rw [Finset.card_image_of_injective _ (fun u₁ u₂ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, hu⟩ | ⟨hvu, huv⟩
          · exact hu
          · exact huv.trans hvu), (hTmem v).2]
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, hUc, smul_eq_mul, mul_comm]
    rw [sparseGnp_def, binomialRandom_real_forall_edge (sparseProb c n) (starEdges S U T) hD,
      hcard, hp]
  have hsum : (sparseGnp c n).real {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = s ∧
        t ≤ ((Finset.univ \ S).filter fun v ↦ k ≤ degIn G S v).card} ≤
      (n.choose s : ℝ) * (n.choose t : ℝ) * ((s.choose k : ℝ) * (c / (n : ℝ)) ^ k) ^ t := by
    calc (sparseGnp c n).real _
        ≤ (sparseGnp c n).real
            (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ⋃ U ∈ (Finset.univ \ S).powersetCard t,
                ⋃ T ∈ Fintype.piFinset (fun _ : U ↦ S.powersetCard k),
                  {G : SimpleGraph (Fin n) | ∀ e ∈ starEdges S U T, e ∈ G.edgeSet}) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ U ∈ (Finset.univ \ S).powersetCard t,
              ∑ T ∈ Fintype.piFinset (fun _ : U ↦ S.powersetCard k),
                (sparseGnp c n).real {G | ∀ e ∈ starEdges S U T, e ∈ G.edgeSet} := by
          refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
          exact (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun U _ ↦ measureReal_biUnion_finset_le _ _)
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ U ∈ (Finset.univ \ S).powersetCard t,
              ((s.choose k : ℝ) * (c / (n : ℝ)) ^ k) ^ t := by
          refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun U hU ↦ ?_
          have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
          have hUc : U.card = t := (Finset.mem_powersetCard.mp hU).2
          rw [Finset.sum_congr rfl (hsingle S hS U hU), Finset.sum_const, Fintype.card_piFinset,
            Finset.prod_const, Finset.card_univ, Fintype.card_coe, hUc, Finset.card_powersetCard,
            hSc, nsmul_eq_mul, Nat.cast_pow, mul_pow, pow_mul]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (n.choose t : ℝ) * ((s.choose k : ℝ) * (c / (n : ℝ)) ^ k) ^ t := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Nat.cast_le.mpr (Nat.choose_le_choose t
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
      _ = (n.choose s : ℝ) * (n.choose t : ℝ) * ((s.choose k : ℝ) * (c / (n : ℝ)) ^ k) ^ t := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_assoc]
  refine hsum.trans ?_
  have hcs : (n.choose s : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s :=
    choose_le_mul_exp_div_pow n s
  have hct : (n.choose t : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (t : ℝ)) ^ t :=
    choose_le_mul_exp_div_pow n t
  have hck : (s.choose k : ℝ) ≤ ((s : ℝ) * Real.exp 1 / (k : ℝ)) ^ k :=
    choose_le_mul_exp_div_pow s k
  have hinner : (s.choose k : ℝ) * (c / (n : ℝ)) ^ k ≤
      ((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ k := by
    calc (s.choose k : ℝ) * (c / (n : ℝ)) ^ k
        ≤ ((s : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * (c / (n : ℝ)) ^ k := by gcongr
      _ = ((s : ℝ) * Real.exp 1 / (k : ℝ) * (c / (n : ℝ))) ^ k := (mul_pow _ _ _).symm
      _ = ((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ k := by congr 1; ring
  calc (n.choose s : ℝ) * (n.choose t : ℝ) * ((s.choose k : ℝ) * (c / (n : ℝ)) ^ k) ^ t
      ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * ((n : ℝ) * Real.exp 1 / (t : ℝ)) ^ t *
          (((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ k) ^ t := by gcongr
    _ = ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * ((n : ℝ) * Real.exp 1 / (t : ℝ)) ^ t *
          ((s : ℝ) * Real.exp 1 * c / ((k : ℝ) * (n : ℝ))) ^ (k * t) := by rw [← pow_mul]

/-- Polylogarithmic decay $(\log n)^m / n^a \to 0$ for any $m \in \mathbb{N}$ and $a > 0$. -/
theorem tendsto_log_pow_div_rpow_zero (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ a) atTop (nhds 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ Real.log y ^ m / y) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ (1 / a) ^ m * (Real.log ((n : ℝ) ^ a) ^ m / (n : ℝ) ^ a))
      atTop (nhds ((1 / a) ^ m * 0)) := tendsto_const_nhds.mul (h0.comp hrpow)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.log_rpow hn_pos, mul_pow, one_div, inv_pow, ← mul_div_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero m ha.ne'), one_mul]

/-- Eventually $(\log n)^2 / n \le n^{-1/2}$. -/
theorem eventually_log_sq_div_n_le_rpow :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
  have h0 := tendsto_log_pow_div_rpow_zero 2 (a := (1 : ℝ) / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp h0).2 1 one_pos] with
    n hn1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.rpow_neg hn_pos.le, ← one_div]
  have hpow : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc (Real.log (n : ℝ)) ^ 2 / (n : ℝ)
      = ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2)) / (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [div_div, ← hpow]
    _ ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr

/-- Eventually $(1/2)^{(\log n)^2} \le n^{-4}$. -/
theorem eventually_half_pow_log_sq_le_rpow :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ ((Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ (-4 : ℝ) := by
  have hlog_big := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 / Real.log 2)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog_big] with n hn2 hbig
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hineq : 4 ≤ Real.log 2 * Real.log (n : ℝ) := (div_le_iff₀' hlog2_pos).mp hbig
  have hexp : (Real.log (n : ℝ)) ^ 2 * Real.log (1 / 2 : ℝ) ≤ -4 * Real.log (n : ℝ) := by
    rw [one_div, Real.log_inv]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_def_of_pos hn_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Eventually $1 \le \log\log n$, $1 \le \log\log\log n$, and
$\log n / (\log\log n)^2 \le \varepsilon(n) \cdot \mathrm{friezeKaronskiLower}(n)$. -/
theorem eventually_log_div_log_log_sq_le_eps_fkLower :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log (n : ℝ)) ∧
      1 ≤ Real.log (Real.log (Real.log (n : ℝ))) ∧
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2 ≤
        epsParam n * friezeKaronskiLower n := by
  have hrat : ∀ᶠ n : ℕ in atTop,
      3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.mp tendsto_thetaParam_zero).2 (2 / 3 : ℝ) (by norm_num)] with
      n hn
    rw [thetaParam_def] at hn
    linarith [show 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) =
      (3 / 4) * (4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) by
      ring]
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_log_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1, hrat, eventually_thetaParam_pos] with
    n hn2 hll1 hlll1 hr hth
  set L := Real.log (n : ℝ)
  set ℓ := Real.log L
  set ℓ₃ := Real.log ℓ
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have heps2 : 4 / ℓ ≤ (epsParam n) ^ 2 := by
    rw [epsParam_sq hth.le, thetaParam_def]
    calc 4 / ℓ = 4 * 1 / ℓ := by ring
      _ ≤ 4 * ℓ₃ / ℓ := by gcongr
  have heps_nn : 0 ≤ epsParam n := epsParam_def n ▸ Real.sqrt_nonneg _
  have heps_lb : 2 / ℓ ≤ epsParam n := by
    have h1 : (2 / ℓ) ^ 2 ≤ (epsParam n) ^ 2 := by
      calc (2 / ℓ) ^ 2 = 4 / ℓ ^ 2 := by ring
        _ ≤ 4 / ℓ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
        _ ≤ (epsParam n) ^ 2 := heps2
    exact le_of_sq_le_sq h1 heps_nn
  have hF_lb : L / (2 * ℓ) ≤ friezeKaronskiLower n := by
    rw [friezeKaronskiLower_def]
    calc L / (2 * ℓ) = (L / ℓ) * (1 / 2) := by ring
      _ ≤ (L / ℓ) * (1 - 3 * ℓ₃ / ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL_pos.le (by linarith))
  refine ⟨hll1, hlll1, ?_⟩
  calc L / ℓ ^ 2 = (2 / ℓ) * (L / (2 * ℓ)) := by field_simp [(by linarith : ℓ ≠ 0)]
    _ ≤ epsParam n * friezeKaronskiLower n :=
        mul_le_mul heps_lb hF_lb (by positivity) heps_nn

/-- Divergence `kZeroParam n → +∞` as `n → ∞`. -/
theorem tendsto_kZeroParam_atTop : Tendsto kZeroParam atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ (thetaParam n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_thetaParam_zero eventually_thetaParam_pos)
  refine (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' ?_
  filter_upwards [eventually_thetaParam_pos] with n hth
  rw [kZeroParam_def, epsParam_sq hth.le, div_eq_mul_inv]

/-- Asymptotic vanishing `sZeroThreshold c n / n → 0` for any `c > 0`. -/
theorem tendsto_sZeroThreshold_div_n_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ sZeroThreshold c n / (n : ℝ)) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / (20 * c)) * (epsParam n) ^ 2) atTop (nhds 0) := by
    have hmul := (tendsto_const_nhds (x := 1 / (20 * c))).mul (tendsto_epsParam_zero.pow 2)
    simpa only [zero_pow two_ne_zero, mul_zero] using hmul
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_epsParam_pos] with n hn1 heps
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']
  field_simp [hnpos.ne', hc.ne']

/-! ### 2. Lemma 7(a) (Interval Bound) -/

/-- **Lemma 7(a)**: w.h.p. uniformly over all vertex sets $S$ with $|S| \le s_0$ and all pairs
$(k_1, k_2)$ with $k_0 < k_1 \le k_2 \le \lfloor \varepsilon \Delta \rfloor$,
$\sum_{k = k_1}^{k_2} a_{k, S} \le (1 + \varepsilon) |S| / k_1$. -/
theorem holdsWhp_sum_extCommonNbrCount_interval_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
        ∀ k₁ k₂ : ℕ, kZeroParam n < (k₁ : ℝ) → k₁ ≤ k₂ →
          k₂ ≤ ⌊epsParam n * (maxDeg G : ℝ)⌋₊ →
          ∑ k ∈ Finset.Icc k₁ k₂, (extCommonNbrCount G S k : ℝ) ≤
            (1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hs₀_rat := tendsto_sZeroThreshold_div_n_zero hc
  have hbad_maxDeg := holdsWhp_iff_tendsto_compl_zero.mp (holdsWhp_maxDeg_le_upper hc)
  have hepsU_rat :
      Tendsto (fun n : ℕ ↦ epsParam n * friezeKaronskiUpper n / (n : ℝ)) atTop (nhds 0) := by
    have hU_rat : Tendsto (fun n : ℕ ↦ friezeKaronskiUpper n / (n : ℝ)) atTop (nhds 0) := by
      have h1 : ∀ᶠ n : ℕ in atTop,
          0 ≤ friezeKaronskiUpper n / (n : ℝ) ∧
            friezeKaronskiUpper n / (n : ℝ) ≤ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos,
          eventually_log_log_log_pos,
          (tendsto_order.mp tendsto_thetaParam_zero).2 (1 : ℝ) one_pos] with
          n hn2 hll hlll hth
        have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
        have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
          have hex : Real.log (Real.log (Real.log (n : ℝ))) + 1 ≤ Real.log (Real.log (n : ℝ)) := by
            simpa [Real.exp_log hll] using
              Real.add_one_le_exp (Real.log (Real.log (Real.log (n : ℝ))))
          linarith
        have hf : friezeKaronskiUpper n ≤ 2 * Real.log (n : ℝ) := by
          rw [friezeKaronskiUpper_def]
          have hth_eq : 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) =
              (3 / 4) * thetaParam n := by rw [thetaParam_def]; ring
          have hr :
              3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ 1 := by
            rw [hth_eq]; linarith
          calc (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
                (1 + 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
              ≤ (Real.log (n : ℝ) / 1) * (1 + 1) := by gcongr
            _ = 2 * Real.log (n : ℝ) := by ring
        have hU_nn : 0 ≤ friezeKaronskiUpper n := by
          rw [friezeKaronskiUpper_def]; positivity
        refine ⟨div_nonneg hU_nn (Nat.cast_nonneg n), ?_⟩
        calc friezeKaronskiUpper n / (n : ℝ) ≤ (2 * Real.log (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hf (Nat.cast_nonneg n)
          _ = 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      have hln0 := tendsto_log_pow_div_rpow_zero 1 (a := 1) one_pos
      have h2ln0 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hln0.congr fun n ↦ by simp)
      exact squeeze_zero' (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2) h2ln0
    have hmul := tendsto_epsParam_zero.mul hU_rat
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ by ring
  have hk_coeff : Tendsto (fun n : ℕ ↦
      Real.exp 2 * (Real.exp 1 * c + 1) ^ 2 * (kZeroParam n) ^ (-((1 : ℝ) / 2)))
      atTop (nhds 0) := by
    have hk_inv : Tendsto (fun n : ℕ ↦ (kZeroParam n) ^ (-((1 : ℝ) / 2))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_kZeroParam_atTop
    simpa using (tendsto_const_nhds (x := Real.exp 2 * (Real.exp 1 * c + 1) ^ 2)).mul hk_inv
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ sZeroThreshold c n →
            ∀ k₁ k₂ : ℕ, kZeroParam n < (k₁ : ℝ) → k₁ ≤ k₂ →
              k₂ ≤ ⌊epsParam n * (maxDeg G : ℝ)⌋₊ →
              ∑ k ∈ Finset.Icc k₁ k₂, (extCommonNbrCount G S k : ℝ) ≤
                (1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ))} ≤
        (sparseGnp c n).real
          {G : SimpleGraph (Fin n) | ¬ ((maxDeg G : ℝ) ≤ friezeKaronskiUpper n)} +
        (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (2 : ℕ),
      eventually_epsParam_pos,
      (tendsto_order.mp tendsto_epsParam_zero).2 (1 / 8 : ℝ) (by norm_num),
      eventually_friezeKaronskiUpper_pos,
      (tendsto_order.mp hs₀_rat).2 (1 / 2 : ℝ) (by norm_num),
      (tendsto_order.mp hepsU_rat).2 (1 / 2 : ℝ) (by norm_num),
      tendsto_kZeroParam_atTop.eventually_ge_atTop (max 4 (2 * Real.exp 1 * c)),
      (tendsto_order.mp hk_coeff).2 (1 / 2 : ℝ) (by norm_num),
      eventually_log_sq_div_n_le_rpow, eventually_half_pow_log_sq_le_rpow] with
      n hp hn2 heps heps18 hU hs₀_half hepsU_half hk0_big hcoeff hlog2 hhalf
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set K₀ : ℕ := ⌊kZeroParam n⌋₊ + 1
    set K₁ : ℕ := ⌊epsParam n * friezeKaronskiUpper n⌋₊
    let badMax : Set (SimpleGraph (Fin n)) :=
      {G | ¬ ((maxDeg G : ℝ) ≤ friezeKaronskiUpper n)}
    let badPair : ℕ → ℕ → Set (SimpleGraph (Fin n)) := fun k₁ s ↦
      {G | ∃ S : Finset (Fin n), S.card = s ∧
        ⌊(1 + epsParam n) * (s : ℝ) / (k₁ : ℝ)⌋₊ + 1 ≤
          ((Finset.univ \ S).filter fun v ↦ k₁ ≤ degIn G S v).card}
    have hcov : {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ sZeroThreshold c n →
            ∀ k₁ k₂ : ℕ, kZeroParam n < (k₁ : ℝ) → k₁ ≤ k₂ →
              k₂ ≤ ⌊epsParam n * (maxDeg G : ℝ)⌋₊ →
              ∑ k ∈ Finset.Icc k₁ k₂, (extCommonNbrCount G S k : ℝ) ≤
                (1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ))} ⊆
        badMax ∪
          ⋃ k₁ ∈ Finset.Icc K₀ K₁, ⋃ s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, badPair k₁ s := by
      intro G hG
      by_cases hM : (maxDeg G : ℝ) ≤ friezeKaronskiUpper n
      · refine Set.mem_union_right _ ?_
        rw [Set.mem_ofPred_eq] at hG
        push Not at hG
        obtain ⟨S, hSc, k₁, k₂, hk₁_gt, hk₁₂, hk₂_le, hsum_gt⟩ := hG
        have hk₁_ge : K₀ ≤ k₁ := Nat.succ_le_of_lt ((Nat.floor_lt (by
          exact (le_max_left (4 : ℝ) _).trans hk0_big |>.trans' (by norm_num))).mpr hk₁_gt)
        have hk₁_le : k₁ ≤ K₁ :=
          hk₁₂.trans (hk₂_le.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hM heps.le)))
        have hsum_nat : ∑ k ∈ Finset.Icc k₁ k₂, extCommonNbrCount G S k ≤
            ((Finset.univ \ S).filter fun v ↦ k₁ ≤ degIn G S v).card := by
          classical
          simp_rw [extCommonNbrCount_eq_card_filter]
          rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
            hab ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))]
          refine Finset.card_le_card fun v hv ↦ ?_
          obtain ⟨k, hk, hv'⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨hvS, hkv⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨hvS, (Finset.mem_Icc.mp hk).1.trans_eq hkv.symm⟩
        have hs_ge_k₁ : k₁ ≤ S.card := by
          by_contra hlt
          have hcard0 : ((Finset.univ \ S).filter fun v ↦ k₁ ≤ degIn G S v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _
            have hle := degIn_le_card G S v
            omega
          have hsum0 : (∑ k ∈ Finset.Icc k₁ k₂, (extCommonNbrCount G S k : ℝ)) = 0 := by
            exact_mod_cast Nat.le_zero.mp (hsum_nat.trans_eq hcard0)
          linarith [show (0 : ℝ) ≤ (1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ) by positivity]
        have ht_le : ⌊(1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ)⌋₊ + 1 ≤
            ((Finset.univ \ S).filter fun v ↦ k₁ ≤ degIn G S v).card := by
          have hlt_real : (1 + epsParam n) * (S.card : ℝ) / (k₁ : ℝ) <
              (((Finset.univ \ S).filter fun v ↦ k₁ ≤ degIn G S v).card : ℝ) :=
            hsum_gt.trans_le (by exact_mod_cast hsum_nat)
          exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hlt_real)
        exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk₁_ge, hk₁_le⟩)
          (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs_ge_k₁, Nat.le_floor hSc⟩)
            ⟨S, rfl, ht_le⟩)
      · exact Set.mem_union_left _ hM
    have hterm_le : ∀ k₁ ∈ Finset.Icc K₀ K₁, ∀ s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊,
        (sparseGnp c n).real (badPair k₁ s) ≤ (n : ℝ) ^ (-4 : ℝ) := by
      intro k₁ hk₁ s hs_mem
      have hk₁_ge : K₀ ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have hk₁_gt : kZeroParam n < (k₁ : ℝ) :=
        (Nat.lt_floor_add_one (kZeroParam n)).trans_le (by exact_mod_cast hk₁_ge)
      have hk₁_2ec : 2 * Real.exp 1 * c ≤ (k₁ : ℝ) :=
        ((le_max_right _ _).trans hk0_big).trans hk₁_gt.le
      have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := lt_of_lt_of_le (by positivity) hk₁_2ec
      have hs_ge : k₁ ≤ s := (Finset.mem_Icc.mp hs_mem).1
      have hs_le_s₀ : (s : ℝ) ≤ sZeroThreshold c n :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hs_mem).2).trans (Nat.floor_le (by
          rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity))
      have hs_le_n : (s : ℝ) ≤ (n : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp hs₀_half
        linarith
      have hk₁_4 : 4 ≤ k₁ := by
        have : (4 : ℝ) ≤ (k₁ : ℝ) := ((le_max_left _ _).trans hk0_big).trans hk₁_gt.le
        exact Nat.cast_le.mp this
      have hs_ge1 : 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_ge1
      set t : ℕ := ⌊(1 + epsParam n) * (s : ℝ) / (k₁ : ℝ)⌋₊ + 1
      have ht_gt : (1 + epsParam n) * (s : ℝ) / (k₁ : ℝ) < (t : ℝ) := by
        dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hraw := probReal_exists_subset_extCommonNbr_ge_le hc (n := n) (s := s) (k := k₁)
        (t := t) hp
      set B : ℝ := ((n : ℝ) * Real.exp 1 / (t : ℝ)) *
        ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ k₁
      set B₀ : ℝ := ((n : ℝ) * Real.exp 1 * (k₁ : ℝ) / ((1 + epsParam n) * (s : ℝ))) *
        ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ k₁
      have hB_pos : 0 < B := by positivity
      have hB₀_pos : 0 < B₀ := by positivity
      have hB_le_B₀ : B ≤ B₀ := by
        dsimp only [B, B₀]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        calc (n : ℝ) * Real.exp 1 * ((1 + epsParam n) * (s : ℝ))
            = (n : ℝ) * Real.exp 1 * (k₁ : ℝ) * ((1 + epsParam n) * (s : ℝ) / (k₁ : ℝ)) := by
              field_simp [hk₁_pos.ne']
          _ ≤ (n : ℝ) * Real.exp 1 * (k₁ : ℝ) * (t : ℝ) := by gcongr
      have hB₀_le1 : B₀ ≤ 1 := by
        have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hs_le_n
        have hec_half : Real.exp 1 * c / (k₁ : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hk₁_pos]; linarith
        have hsn_s₀ : (s : ℝ) / (n : ℝ) ≤ (epsParam n) ^ 2 / (20 * c) := by
          rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne'] at hs_le_s₀
          exact (div_le_div_of_nonneg_right hs_le_s₀ hn_pos.le).trans_eq
            (by field_simp [hn_pos.ne'])
        have hsn_ec : (s : ℝ) / (n : ℝ) * (Real.exp 1 * c) ≤ Real.exp 1 / 20 := by
          calc (s : ℝ) / (n : ℝ) * (Real.exp 1 * c)
              ≤ ((epsParam n) ^ 2 / (20 * c)) * (Real.exp 1 * c) := by gcongr
            _ = Real.exp 1 * (epsParam n) ^ 2 / 20 := by field_simp [hc.ne']
            _ ≤ Real.exp 1 * 1 / 20 := by gcongr; nlinarith [heps.le, heps18.le]
            _ = Real.exp 1 / 20 := by ring
        have hpow_le : ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ))) ^ (k₁ - 2) ≤ 1 :=
          pow_le_one₀ (by positivity) (by
            calc (s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ))
                ≤ 1 * (1 / 2) := mul_le_mul hsn_le1 hec_half (by positivity) zero_le_one
              _ ≤ 1 := by norm_num)
        have hpow_split :
            ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ k₁ =
              ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ 2 *
                ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ))) ^ (k₁ - 2) := by
          have hk₁_eq : 2 + (k₁ - 2) = k₁ := by omega
          have heq_base : (s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ)) =
              (s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ)) := by ring
          calc ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ k₁
              = ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ (2 + (k₁ - 2)) :=
                congrArg _ hk₁_eq.symm
            _ = ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ 2 *
                  ((s : ℝ) * Real.exp 1 * c / ((k₁ : ℝ) * (n : ℝ))) ^ (k₁ - 2) := pow_add _ _ _
            _ = _ := by rw [heq_base]
        have heq_B₀ : B₀ = (Real.exp 1 / (1 + epsParam n)) *
            ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c)) * (Real.exp 1 * c / (k₁ : ℝ)) *
            ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ))) ^ (k₁ - 2) := by
          dsimp only [B₀]
          rw [hpow_split]
          field_simp [hn_pos.ne', hs_pos.ne', hk₁_pos.ne',
            (by linarith [heps.le] : 1 + epsParam n ≠ 0)]
        rw [heq_B₀]
        have he_div : Real.exp 1 / (1 + epsParam n) ≤ 4 :=
          (div_le_self (Real.exp_pos 1).le (by linarith [heps.le])).trans exp_one_le_four
        calc (Real.exp 1 / (1 + epsParam n)) *
              ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c)) * (Real.exp 1 * c / (k₁ : ℝ)) *
              ((s : ℝ) / (n : ℝ) * (Real.exp 1 * c / (k₁ : ℝ))) ^ (k₁ - 2)
            ≤ 4 * (4 / 20) * (1 / 2) * 1 := by
              gcongr
              exact hsn_ec.trans (div_le_div_of_nonneg_right exp_one_le_four (by norm_num))
          _ ≤ 1 := by norm_num
      have hB_le1 : B ≤ 1 := hB_le_B₀.trans hB₀_le1
      set sn : ℝ := (s : ℝ) / (n : ℝ)
      have hsn_pos : 0 < sn := by positivity
      have hsn_le1 : sn ≤ 1 := (div_le_one hn_pos).mpr hs_le_n
      set r : ℝ := (1 + epsParam n) / (k₁ : ℝ)
      have hr_pos : 0 < r := by positivity
      have hr_le_half : r ≤ epsParam n / 2 := by
        have hk_gt : 2 / (epsParam n) ^ 2 < (k₁ : ℝ) := by rwa [kZeroParam_def] at hk₁_gt
        have hk_mul : 2 < (k₁ : ℝ) * (epsParam n) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos heps)).mp hk_gt
        rw [show r = (1 + epsParam n) / (k₁ : ℝ) from rfl, div_le_div_iff₀ hk₁_pos two_pos]
        have h98 : 2 * (1 + epsParam n) ≤ 2 * (1 + 1 / 8) := by linarith [heps18.le]
        nlinarith [heps.le, heps18.le]
      have hr_le_12 : r ≤ 1 / 2 := hr_le_half.trans (by linarith [heps18.le])
      have hB_rpow : B ^ t ≤ B₀ ^ (r * (s : ℝ)) := by
        have hrt : r * (s : ℝ) ≤ (t : ℝ) := by
          dsimp only [r]
          rw [div_mul_eq_mul_div]
          exact ht_gt.le
        calc B ^ t = B ^ (t : ℝ) := (Real.rpow_natCast B t).symm
          _ ≤ B ^ (r * (s : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hB_pos hB_le1 hrt
          _ ≤ B₀ ^ (r * (s : ℝ)) := Real.rpow_le_rpow hB_pos.le hB_le_B₀ (by positivity)
      have hprod_eq : ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * B₀ ^ (r * (s : ℝ)) =
          (sn ^ (epsParam n - r) * (Real.exp 1 *
            (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r *
            (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n))) ^ (s : ℝ) := by
        have hB₀_split : B₀ =
            ((Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) * sn⁻¹) *
            (sn * (Real.exp 1 * c / (k₁ : ℝ))) ^ (k₁ : ℕ) := by
          dsimp only [B₀, sn]
          field_simp [hn_pos.ne', hs_pos.ne', hk₁_pos.ne',
            (by linarith [heps.le] : 1 + epsParam n ≠ 0)]
        have hB₀_r : B₀ ^ r =
            ((Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r * (sn⁻¹) ^ r) *
            (sn ^ (1 + epsParam n) * (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n)) := by
          rw [hB₀_split, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity),
            show (k₁ : ℝ) * r = 1 + epsParam n by dsimp only [r]; field_simp [hk₁_pos.ne'],
            Real.mul_rpow (by positivity) (by positivity)]
        have hpow_sn : sn⁻¹ * (sn⁻¹) ^ r * sn ^ (1 + epsParam n) = sn ^ (epsParam n - r) := by
          rw [← Real.rpow_neg_one sn, ← Real.rpow_mul hsn_pos.le,
            ← Real.rpow_add hsn_pos, ← Real.rpow_add hsn_pos]
          congr 1
          ring
        rw [← Real.rpow_natCast, Real.rpow_mul hB₀_pos.le, hB₀_r,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) *
              (((Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r * (sn⁻¹) ^ r) *
              (sn ^ (1 + epsParam n) * (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n)))
            = (sn⁻¹ * (sn⁻¹) ^ r * sn ^ (1 + epsParam n)) *
                (Real.exp 1 * (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r *
                  (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n)) := by
                dsimp only [sn]; rw [inv_div]; ring
          _ = _ := by rw [hpow_sn]
      have hcoeff_le : Real.exp 1 * (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r *
          (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n) ≤ 1 / 2 := by
        have hk1_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₁)
        have h1pe_ge1 : (1 : ℝ) ≤ 1 + epsParam n := by linarith [heps.le]
        have h1pe_le2 : 1 + epsParam n ≤ 2 := by linarith [heps18.le]
        have hpart1 : (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r ≤
            Real.exp 1 * (k₁ : ℝ) ^ ((1 : ℝ) / 2) := by
          have hbase1 : 1 ≤ Real.exp 1 * (k₁ : ℝ) :=
            one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hk1_ge1
          calc (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r
              ≤ (Real.exp 1 * (k₁ : ℝ)) ^ r :=
                Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) h1pe_ge1) hr_pos.le
            _ ≤ (Real.exp 1 * (k₁ : ℝ)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le hbase1 hr_le_12
            _ = Real.exp 1 ^ ((1 : ℝ) / 2) * (k₁ : ℝ) ^ ((1 : ℝ) / 2) :=
                Real.mul_rpow (Real.exp_pos 1).le hk₁_pos.le
            _ ≤ Real.exp 1 * (k₁ : ℝ) ^ ((1 : ℝ) / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                simpa using Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one)
                  (by norm_num : (1 : ℝ) / 2 ≤ 1)
        have hpart2 : (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n) ≤
            (Real.exp 1 * c + 1) ^ 2 * (k₁ : ℝ) ^ (-1 : ℝ) := by
          have hnum : (Real.exp 1 * c + 1) ^ (1 + epsParam n) ≤ (Real.exp 1 * c + 1) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [mul_pos (Real.exp_pos 1) hc]) h1pe_le2
          have hden : (k₁ : ℝ) ^ (-(1 + epsParam n)) ≤ (k₁ : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk1_ge1 (by linarith [heps.le])
          calc (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n)
              ≤ ((Real.exp 1 * c + 1) / (k₁ : ℝ)) ^ (1 + epsParam n) :=
                Real.rpow_le_rpow (by positivity)
                  (div_le_div_of_nonneg_right (by linarith) hk₁_pos.le) (by positivity)
            _ = (Real.exp 1 * c + 1) ^ (1 + epsParam n) * ((k₁ : ℝ)⁻¹) ^ (1 + epsParam n) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
            _ = (Real.exp 1 * c + 1) ^ (1 + epsParam n) * (k₁ : ℝ) ^ (-(1 + epsParam n)) := by
                rw [← Real.rpow_neg_one (k₁ : ℝ), ← Real.rpow_mul hk₁_pos.le]
                congr 2; ring
            _ ≤ (Real.exp 1 * c + 1) ^ (2 : ℝ) * (k₁ : ℝ) ^ (-1 : ℝ) := by gcongr
            _ = (Real.exp 1 * c + 1) ^ 2 * (k₁ : ℝ) ^ (-1 : ℝ) := by norm_num
        have hk_rpow : (k₁ : ℝ) ^ ((1 : ℝ) / 2) * (k₁ : ℝ) ^ (-1 : ℝ) ≤
            (kZeroParam n) ^ (-((1 : ℝ) / 2)) := by
          have hk0_pos : 0 < kZeroParam n := by rw [kZeroParam_def]; positivity
          rw [← Real.rpow_add hk₁_pos, show (1 : ℝ) / 2 + -1 = -((1 : ℝ) / 2) by norm_num]
          exact Real.rpow_le_rpow_of_nonpos hk0_pos hk₁_gt.le (by norm_num)
        calc Real.exp 1 * (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r *
              (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n)
            ≤ Real.exp 1 * (Real.exp 1 * (k₁ : ℝ) ^ ((1 : ℝ) / 2)) *
                ((Real.exp 1 * c + 1) ^ 2 * (k₁ : ℝ) ^ (-1 : ℝ)) := by gcongr
          _ = Real.exp 2 * (Real.exp 1 * c + 1) ^ 2 *
                ((k₁ : ℝ) ^ ((1 : ℝ) / 2) * (k₁ : ℝ) ^ (-1 : ℝ)) := by
                rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
                ring
          _ ≤ Real.exp 2 * (Real.exp 1 * c + 1) ^ 2 * (kZeroParam n) ^ (-((1 : ℝ) / 2)) := by
                gcongr
          _ ≤ 1 / 2 := hcoeff.le
      have hprob_main : (sparseGnp c n).real (badPair k₁ s) ≤
          (sn ^ (epsParam n - r) * (1 / 2 : ℝ)) ^ (s : ℝ) := by
        calc (sparseGnp c n).real (badPair k₁ s)
            ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * B ^ t := by
              refine hraw.trans_eq ?_
              dsimp only [B]
              rw [mul_assoc, pow_mul, ← mul_pow]
          _ ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * B₀ ^ (r * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hB_rpow (by positivity)
          _ = (sn ^ (epsParam n - r) * (Real.exp 1 *
                (Real.exp 1 * (k₁ : ℝ) / (1 + epsParam n)) ^ r *
                (Real.exp 1 * c / (k₁ : ℝ)) ^ (1 + epsParam n))) ^ (s : ℝ) := hprod_eq
          _ ≤ (sn ^ (epsParam n - r) * (1 / 2 : ℝ)) ^ (s : ℝ) := by gcongr
      refine hprob_main.trans ?_
      by_cases hs_log : (s : ℝ) ≤ (Real.log (n : ℝ)) ^ 2
      · have hsn_log : sn ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
          calc sn ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by dsimp only [sn]; gcongr
            _ ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) := hlog2
        have hexp_ge8 : 8 ≤ (epsParam n - r) * (s : ℝ) := by
          have hk_gt : 2 / (epsParam n) ^ 2 < (k₁ : ℝ) := by rwa [kZeroParam_def] at hk₁_gt
          have hks : 2 / (epsParam n) ^ 2 ≤ (s : ℝ) := hk_gt.le.trans (by exact_mod_cast hs_ge)
          have heps_s : 1 / epsParam n ≤ (epsParam n / 2) * (s : ℝ) := by
            calc 1 / epsParam n = (epsParam n / 2) * (2 / (epsParam n) ^ 2) := by
                  field_simp [heps.ne']
              _ ≤ (epsParam n / 2) * (s : ℝ) := by gcongr
          have h8 : 8 ≤ 1 / epsParam n := by
            rw [le_div_iff₀ heps]; linarith [heps18.le]
          calc (8 : ℝ) ≤ 1 / epsParam n := h8
            _ ≤ (epsParam n / 2) * (s : ℝ) := heps_s
            _ ≤ (epsParam n - r) * (s : ℝ) := by gcongr; linarith
        have hn12_le1 : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        calc (sn ^ (epsParam n - r) * (1 / 2 : ℝ)) ^ (s : ℝ)
            ≤ (sn ^ (epsParam n - r) * 1) ^ (s : ℝ) := by gcongr; norm_num
          _ = sn ^ ((epsParam n - r) * (s : ℝ)) := by
              rw [mul_one, ← Real.rpow_mul hsn_pos.le]
          _ ≤ ((n : ℝ) ^ (-((1 : ℝ) / 2))) ^ ((epsParam n - r) * (s : ℝ)) :=
              Real.rpow_le_rpow hsn_pos.le hsn_log (by positivity)
          _ ≤ ((n : ℝ) ^ (-((1 : ℝ) / 2))) ^ (8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hn12_le1 hexp_ge8
          _ = (n : ℝ) ^ (-4 : ℝ) := by
              rw [← Real.rpow_mul hn_pos.le]; norm_num
      · have hs_gt : (Real.log (n : ℝ)) ^ 2 < (s : ℝ) := lt_of_not_ge hs_log
        have hsn_pow_le1 : sn ^ (epsParam n - r) ≤ 1 :=
          Real.rpow_le_one hsn_pos.le hsn_le1 (by linarith)
        calc (sn ^ (epsParam n - r) * (1 / 2 : ℝ)) ^ (s : ℝ)
            ≤ (1 * (1 / 2 : ℝ)) ^ (s : ℝ) := by gcongr
          _ = (1 / 2 : ℝ) ^ (s : ℝ) := by rw [one_mul]
          _ ≤ (1 / 2 : ℝ) ^ ((Real.log (n : ℝ)) ^ 2) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs_gt.le
          _ ≤ (n : ℝ) ^ (-4 : ℝ) := hhalf
    have hK₁_le : ((K₁ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : (K₁ : ℝ) ≤ epsParam n * friezeKaronskiUpper n :=
        Nat.floor_le (mul_nonneg heps.le hU.le)
      have h2 := (div_lt_iff₀ hn_pos).mp hepsU_half
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      push_cast; linarith
    have hs₀_le : ((⌊sZeroThreshold c n⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : (⌊sZeroThreshold c n⌋₊ : ℝ) ≤ sZeroThreshold c n :=
        Nat.floor_le (by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity)
      have h2 := (div_lt_iff₀ hn_pos).mp hs₀_half
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      push_cast; linarith
    calc (sparseGnp c n).real {G | ¬ _}
        ≤ (sparseGnp c n).real (badMax ∪ ⋃ k₁ ∈ Finset.Icc K₀ K₁,
            ⋃ s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, badPair k₁ s) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ (sparseGnp c n).real badMax +
            (sparseGnp c n).real (⋃ k₁ ∈ Finset.Icc K₀ K₁,
              ⋃ s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, badPair k₁ s) :=
          measureReal_union_le _ _
      _ ≤ (sparseGnp c n).real badMax + ∑ k₁ ∈ Finset.Icc K₀ K₁,
            ∑ s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, (sparseGnp c n).real (badPair k₁ s) := by
          refine add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans ?_)
          exact Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ (sparseGnp c n).real badMax + ∑ _k₁ ∈ Finset.Icc K₀ K₁,
            ∑ _s ∈ Finset.Icc _k₁ ⌊sZeroThreshold c n⌋₊, (n : ℝ) ^ (-4 : ℝ) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun s hs ↦ ?_)
          exact hterm_le k₁ hk₁ s hs
      _ ≤ (sparseGnp c n).real badMax + (n : ℝ) ^ (-2 : ℝ) := by
          refine add_le_add le_rfl ?_
          have hsum_s : ∀ k₁ : ℕ, ∑ _s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, (n : ℝ) ^ (-4 : ℝ) ≤
              (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) := fun k₁ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard :
                (Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊).card ≤ ⌊sZeroThreshold c n⌋₊ + 1 := by
              rw [Nat.card_Icc]; omega
            exact (Nat.cast_le.mpr hcard).trans hs₀_le
          have hcard_k : ((Finset.Icc K₀ K₁).card : ℝ) ≤ (n : ℝ) := by
            have hcard : (Finset.Icc K₀ K₁).card ≤ K₁ + 1 := by
              rw [Nat.card_Icc]; omega
            exact (Nat.cast_le.mpr hcard).trans hK₁_le
          calc ∑ k₁ ∈ Finset.Icc K₀ K₁,
                ∑ _s ∈ Finset.Icc k₁ ⌊sZeroThreshold c n⌋₊, (n : ℝ) ^ (-4 : ℝ)
              ≤ ∑ _k₁ ∈ Finset.Icc K₀ K₁, (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) :=
                Finset.sum_le_sum fun k₁ _ ↦ hsum_s k₁
            _ = ((Finset.Icc K₀ K₁).card : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) := by gcongr
            _ = (n : ℝ) ^ (-2 : ℝ) := by
                rw [← mul_assoc, ← sq, ← Real.rpow_natCast (n : ℝ) 2,
                  ← Real.rpow_add hn_pos]; norm_num
  have hlim : Tendsto (fun n : ℕ ↦
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ ((maxDeg G : ℝ) ≤ friezeKaronskiUpper n)} +
        (n : ℝ) ^ (-2 : ℝ)) atTop (nhds 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa using hbad_maxDeg.add hrpow
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

end Papers.arxiv_2312_03563
