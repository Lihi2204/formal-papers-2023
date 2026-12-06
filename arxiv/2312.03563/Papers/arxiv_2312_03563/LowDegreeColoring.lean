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
public import Papers.arxiv_2312_03563.ExternalNeighbors
public import Papers.arxiv_2312_03563.MaxDegree
public import Papers.arxiv_2312_03563.SquareEdgeCount
public import Papers.arxiv_2312_03563.TypeOneSum

/-!
# Low-Degree Type-2 Square-Edge Bounds and Hereditary List Coloring (Lemma 8, Corollary 9)

This module establishes the Type-2 induced square-edge bound (repaired Lemma 8),
its w.h.p. counterexample when $S \cap V_\varepsilon(G) = \emptyset$ is omitted, the combined
sparse induced square-edge density bound in Equation (4) on $[n] \setminus W_\varepsilon(G)$, and
Corollary 9 in Lean with standard axioms.

## Main declarations

- `holdsWhp_typeTwoWeight_le`, `tendsto_unrestricted_lem5_false_one`: Repaired Lemma 8
  establishing $A_2(S) \le (2c + 1/2)\varepsilon \Delta |S|$ for sets $S$
  disjoint from $V_\varepsilon(G)$ with $|S| \le s_0$, together with a w.h.p. counterexample
  witnessed by $N[v_0]$ ($\Delta(G) = d(v_0)$) when $S \cap V_\varepsilon(G) = \emptyset$ is
  omitted.
- `holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three`,
  `holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le`,
  `holdsWhp_isChoosable_induce_compl_wEpsSet`: Equation (4) ($e_{G^2}(S) \le
  (6 + 2c)\varepsilon \Delta |S|$ for all $S$ disjoint from $W_\varepsilon(G)$), its tightened
  counterpart $e_{G^2}(S) \le 3\varepsilon \Delta |S|$, and Corollary 9, proving that
  $G^2[[n] \setminus W_\varepsilon(G)]$ is
  $(\lfloor (6 + 2c)\varepsilon \Delta \rfloor + 1)$-choosable w.h.p.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (Lemma 8, Equation (4), Corollary 9, lines 602–620):
  `holdsWhp_typeTwoWeight_le`, `tendsto_unrestricted_lem5_false_one`,
  `holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le`,
  `holdsWhp_isChoosable_induce_compl_wEpsSet`.
- Section 3.5 (Proof of Lemma 8, lines 736–751): `holdsWhp_typeTwoWeight_le`,
  `tendsto_unrestricted_lem5_false_one`.

## Formalization Notes

1. In `arXiv:2312.03563v1`, Lemma 8 (`main.tex:604-606`) states
   $A_2(S) \le (2c + 1/2)\varepsilon \Delta |S|$ for all $|S| \le n / (10 c k_0)$ without
   requiring $S \subseteq [n] \setminus V_\varepsilon(G)$, although its proof (Equation (9),
   line 740) restricts to $d(v) \le \varepsilon \Delta$. Without $S \cap V_\varepsilon(G) =
   \emptyset$, taking $S = \{v_0\} \cup N_G(v_0)$ for a vertex of degree $\Delta$ yields
   $A_2(S) \ge \Delta(\Delta + 1)/2 > (2c + 1/2)\varepsilon \Delta |S|$ w.h.p.
   (`tendsto_unrestricted_lem5_false_one`). Adding `Disjoint S (vEpsSet G)` repairs Lemma 8
   (`holdsWhp_typeTwoWeight_le`), including the $0 < c < 1$ case via a constant degree cutoff
   $K = \lceil 12 / c \rceil + 1$, and suffices for Equation (4) and Corollary 9 since
   $S \cap W_\varepsilon(G) = \emptyset \implies S \cap V_\varepsilon(G) = \emptyset$.
2. In Corollary 9, the general hereditary edge-density induction lemma in the proof
   (`main.tex:619`) gives $(\lfloor 2r \rfloor + 1)$-choosability rather than $(r + 1)$-choosability
   (`Defs.lean`). Tightening the induced $G^2$-edge bound on $S \subseteq [n] \setminus
   W_\varepsilon(G)$ to $3\varepsilon \Delta |S|$
   (`holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three`) nevertheless recovers the
   paper's exact $(\lfloor (6 + 2c)\varepsilon \Delta \rfloor + 1)$-choosability in
   `holdsWhp_isChoosable_induce_compl_wEpsSet`.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Repaired Lemma 8 and Counterexample Without `Disjoint S (vEpsSet G)` -/

private lemma degIn_eq_card_filter {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidablePred fun u ↦ G.Adj v u] :
    degIn G S v = (S.filter fun u ↦ G.Adj v u).card := by
  rw [degIn_eq_ncard_inter, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [and_comm]

private lemma sum_degIn_subset_le {V : Type*} (G : SimpleGraph V) {H S : Finset V} (hHS : H ⊆ S) :
    ∑ v ∈ H, degIn G S v ≤ inducedEdgeCount G S + inducedEdgeCount G H := by
  classical
  have hsplit_v : ∀ v ∈ H, degIn G S v = degIn G H v + degIn G (S \ H) v := fun v _ ↦ by
    rw [degIn_eq_card_filter, degIn_eq_card_filter, degIn_eq_card_filter]
    have hdisj : Disjoint (H.filter fun u ↦ G.Adj v u) ((S \ H).filter fun u ↦ G.Adj v u) :=
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).2 (Finset.mem_filter.mp hu₁).1
    have hunion : S.filter (fun u ↦ G.Adj v u) =
        (H.filter fun u ↦ G.Adj v u) ∪ ((S \ H).filter fun u ↦ G.Adj v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨huS, hadj⟩ ↦ by
          by_cases huH : u ∈ H
          · exact Or.inl ⟨huH, hadj⟩
          · exact Or.inr ⟨⟨huS, huH⟩, hadj⟩,
        fun h ↦ h.elim (fun ⟨huH, hadj⟩ ↦ ⟨hHS huH, hadj⟩)
          (fun ⟨⟨huS, _⟩, hadj⟩ ↦ ⟨huS, hadj⟩)⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsplit_u : ∀ u ∈ S \ H, degIn G S u = degIn G H u + degIn G (S \ H) u := fun u _ ↦ by
    rw [degIn_eq_card_filter, degIn_eq_card_filter, degIn_eq_card_filter]
    have hdisj : Disjoint (H.filter fun w ↦ G.Adj u w) ((S \ H).filter fun w ↦ G.Adj u w) :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).2 (Finset.mem_filter.mp hw₁).1
    have hunion : S.filter (fun w ↦ G.Adj u w) =
        (H.filter fun w ↦ G.Adj u w) ∪ ((S \ H).filter fun w ↦ G.Adj u w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hwS, hadj⟩ ↦ by
          by_cases hwH : w ∈ H
          · exact Or.inl ⟨hwH, hadj⟩
          · exact Or.inr ⟨⟨hwS, hwH⟩, hadj⟩,
        fun h ↦ h.elim (fun ⟨hwH, hadj⟩ ↦ ⟨hHS hwH, hadj⟩)
          (fun ⟨⟨hwS, _⟩, hadj⟩ ↦ ⟨hwS, hadj⟩)⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcross : ∑ v ∈ H, degIn G (S \ H) v = ∑ u ∈ S \ H, degIn G H u := by
    simp_rw [degIn_eq_card_filter]
    have hl : ∑ v ∈ H, ((S \ H).filter fun u ↦ G.Adj v u).card =
        ((H ×ˢ (S \ H)).filter fun p ↦ G.Adj p.1 p.2).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
        (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hp21, hp22⟩ := Finset.mem_filter.mp hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp21⟩, hp22⟩)
        (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
        (fun q hq ↦ by
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq11, hq12⟩ := Finset.mem_product.mp hq1
          exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨hq11, Finset.mem_filter.mpr ⟨hq12, hq2⟩⟩, rfl⟩)
    have hr : ∑ u ∈ S \ H, (H.filter fun v ↦ G.Adj u v).card =
        ((H ×ˢ (S \ H)).filter fun p ↦ G.Adj p.1 p.2).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hp21, hp22⟩ := Finset.mem_filter.mp hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp21, hp1⟩, hp22.symm⟩)
        (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h)))
        (fun q hq ↦ by
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq11, hq12⟩ := Finset.mem_product.mp hq1
          exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨hq12, Finset.mem_filter.mpr ⟨hq11, hq2.symm⟩⟩,
            rfl⟩)
    exact hl.trans hr.symm
  have hS_split : ∑ v ∈ S, degIn G S v = (∑ v ∈ H, degIn G S v) + ∑ u ∈ S \ H, degIn G S u := by
    rw [← Finset.sum_sdiff hHS, add_comm]
  have hH_sum : ∑ v ∈ H, degIn G S v =
      2 * inducedEdgeCount G H + ∑ v ∈ H, degIn G (S \ H) v := by
    rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib,
      two_mul_inducedEdgeCount_eq_sum_degIn]
  have hSH_sum : ∑ u ∈ S \ H, degIn G S u =
      ∑ v ∈ H, degIn G (S \ H) v + 2 * inducedEdgeCount G (S \ H) := by
    rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib, ← hcross,
      two_mul_inducedEdgeCount_eq_sum_degIn]
  have htwo := two_mul_inducedEdgeCount_eq_sum_degIn G S
  omega

/-- **Repaired Lemma 8**: w.h.p. for every subset $S$ disjoint from
$V_\varepsilon(G)$ with $|S| \le s_0$, $A_2(S) \le (2c + 1/2)\varepsilon \Delta |S|$. -/
theorem holdsWhp_typeTwoWeight_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), Disjoint S (vEpsSet G) → (S.card : ℝ) ≤ sZeroThreshold c n →
        (typeTwoWeight G S : ℝ) ≤
          (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
  by_cases hc1 : 1 ≤ c
  · refine (holdsWhp_inducedEdgeCount_le_two_mul_c hc1).mono_eventually ?_
    filter_upwards [eventually_epsParam_pos] with n _ G hG S hdisj hSc
    have hdeg_le : ∀ v ∈ S, (degIn G S v : ℝ) ≤ epsParam n * (maxDeg G : ℝ) := fun v hv ↦ by
      have hv_not : v ∉ vEpsSet G := Finset.disjoint_left.mp hdisj hv
      have hlt : (deg G v : ℝ) < epsParam n * (maxDeg G : ℝ) :=
        deg_lt_of_notMem_highDegSet (vEpsSet_def G ▸ hv_not)
      exact (Nat.cast_le.mpr (degIn_le_deg G S v)).trans hlt.le
    calc (typeTwoWeight G S : ℝ)
        ≤ (epsParam n * (maxDeg G : ℝ)) * ((inducedEdgeCount G S : ℝ) + (S.card : ℝ) / 2) :=
          typeTwoWeight_le_of_forall_degIn_le G S hdeg_le
      _ ≤ (epsParam n * (maxDeg G : ℝ)) * (2 * c * (S.card : ℝ) + (S.card : ℝ) / 2) := by
          gcongr
          exact hG S hSc
      _ = (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
  · have hc_lt : c < 1 := lt_of_not_ge hc1
    set K : ℕ := ⌈12 / c⌉₊ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hK_bound : (2 + c) / (K : ℝ) ≤ c / 4 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num)]
      have h12 : 12 / c ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hcK : 12 ≤ c * (K : ℝ) := (div_le_iff₀' hc).mp h12
      nlinarith
    have hK2_lim : Tendsto (fun n : ℕ ↦
        (K : ℝ) ^ 2 / (epsParam n * friezeKaronskiLower n)) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (epsParam n * friezeKaronskiLower n)⁻¹) atTop (nhds 0) := by
        refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _
          (eventually_log_div_log_log_sq_le_eps_fkLower.mono fun _ h ↦ h.2.2) ?_)
        have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
        have hinv2 : Tendsto (fun x : ℝ ↦ x / Real.log x ^ 2) atTop atTop := by
          refine Tendsto.congr' (f₁ := fun x : ℝ ↦ (Real.log x ^ 2 / x)⁻¹)
            (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [inv_div]) ?_
          refine tendsto_inv_nhdsGT_zero.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_)
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (zero_lt_one.trans hx)
        exact hinv2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (K : ℝ) ^ 2)).mul hinv
    have hall := (holdsWhp_inducedEdgeCount_le_one_add_half_c hc hc_lt.le).and
      (holdsWhp_lower_le_maxDeg hc)
    refine hall.mono_eventually ?_
    filter_upwards [eventually_epsParam_pos, eventually_friezeKaronskiLower_pos,
      (tendsto_order.mp hK2_lim).2 c hc] with n heps hF hK2_lt G ⟨h_edg, h_max⟩ S hdisj hSc
    have hK2_le : (K : ℝ) ^ 2 ≤ c * (epsParam n * (maxDeg G : ℝ)) := by
      have h1 : (K : ℝ) ^ 2 ≤ c * (epsParam n * friezeKaronskiLower n) :=
        (div_lt_iff₀ (mul_pos heps hF)).mp hK2_lt |>.le
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_max heps.le) hc.le)
    classical
    let H : Finset (Fin n) := S.filter fun v ↦ K ≤ degIn G S v
    have hHS : H ⊆ S := Finset.filter_subset _ _
    have hH_card : (H.card : ℝ) ≤ (c / 4) * (S.card : ℝ) := by
      have hsum_K : (K : ℝ) * (H.card : ℝ) ≤ ∑ v ∈ H, (degIn G S v : ℝ) := by
        calc (K : ℝ) * (H.card : ℝ) = ∑ _v ∈ H, (K : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ H, (degIn G S v : ℝ) :=
              Finset.sum_le_sum fun v hv ↦ Nat.cast_le.mpr (Finset.mem_filter.mp hv).2
      have hsum_S : ∑ v ∈ H, (degIn G S v : ℝ) ≤ 2 * (inducedEdgeCount G S : ℝ) := by
        have h1 : ∑ v ∈ H, degIn G S v ≤ ∑ v ∈ S, degIn G S v :=
          Finset.sum_le_sum_of_subset hHS
        rw [← two_mul_inducedEdgeCount_eq_sum_degIn] at h1
        exact_mod_cast h1
      have h2e : 2 * (inducedEdgeCount G S : ℝ) ≤ (2 + c) * (S.card : ℝ) := by
        have := h_edg S hSc
        linarith
      calc (H.card : ℝ) ≤ ((2 + c) / (K : ℝ)) * (S.card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
            linarith
        _ ≤ (c / 4) * (S.card : ℝ) := mul_le_mul_of_nonneg_right hK_bound (Nat.cast_nonneg _)
    have hH_deg_sum : ∑ v ∈ H, (degIn G S v : ℝ) ≤ (1 + 7 * c / 8) * (S.card : ℝ) := by
      have hsub_le : (∑ v ∈ H, (degIn G S v : ℝ)) ≤
          (inducedEdgeCount G S : ℝ) + (inducedEdgeCount G H : ℝ) := by
        exact_mod_cast sum_degIn_subset_le G hHS
      have hHSc : (H.card : ℝ) ≤ sZeroThreshold c n :=
        (Nat.cast_le.mpr (Finset.card_le_card hHS)).trans hSc
      have hedg_S : (inducedEdgeCount G S : ℝ) ≤ (1 + c / 2) * (S.card : ℝ) := h_edg S hSc
      have hedg_H : (inducedEdgeCount G H : ℝ) ≤ (3 * c / 8) * (S.card : ℝ) := by
        calc (inducedEdgeCount G H : ℝ) ≤ (1 + c / 2) * (H.card : ℝ) := h_edg H hHSc
          _ ≤ (1 + 1 / 2) * ((c / 4) * (S.card : ℝ)) := by gcongr
          _ = (3 * c / 8) * (S.card : ℝ) := by ring
      linarith
    have hterm_cast : ∀ v : Fin n,
        ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) =
          (degIn G S v : ℝ) * ((degIn G S v : ℝ) + 1) / 2 := fun v ↦ by
      have hd : 2 ∣ degIn G S v * (degIn G S v + 1) := (Nat.even_mul_succ_self _).two_dvd
      rw [Nat.cast_div hd (by norm_num)]
      push_cast
      rfl
    have hH_wt : ∑ v ∈ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) ≤
        (1 / 2 + 9 * c / 16) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
      have hstep : ∀ v ∈ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) ≤
          (epsParam n * (maxDeg G : ℝ) / 2) * ((degIn G S v : ℝ) + 1) := fun v hv ↦ by
        rw [hterm_cast]
        have hv_not : v ∉ vEpsSet G := Finset.disjoint_left.mp hdisj (hHS hv)
        have hlt : (deg G v : ℝ) < epsParam n * (maxDeg G : ℝ) :=
          deg_lt_of_notMem_highDegSet (vEpsSet_def G ▸ hv_not)
        have hle : (degIn G S v : ℝ) ≤ epsParam n * (maxDeg G : ℝ) :=
          (Nat.cast_le.mpr (degIn_le_deg G S v)).trans hlt.le
        have hnn : (0 : ℝ) ≤ ((degIn G S v : ℝ) + 1) / 2 := by positivity
        calc (degIn G S v : ℝ) * ((degIn G S v : ℝ) + 1) / 2
            = (degIn G S v : ℝ) * (((degIn G S v : ℝ) + 1) / 2) := by ring
          _ ≤ (epsParam n * (maxDeg G : ℝ)) * (((degIn G S v : ℝ) + 1) / 2) :=
              mul_le_mul_of_nonneg_right hle hnn
          _ = (epsParam n * (maxDeg G : ℝ) / 2) * ((degIn G S v : ℝ) + 1) := by ring
      calc ∑ v ∈ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ)
          ≤ ∑ v ∈ H, (epsParam n * (maxDeg G : ℝ) / 2) * ((degIn G S v : ℝ) + 1) :=
            Finset.sum_le_sum hstep
        _ = (epsParam n * (maxDeg G : ℝ) / 2) * ((∑ v ∈ H, (degIn G S v : ℝ)) + (H.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (epsParam n * (maxDeg G : ℝ) / 2) *
              ((1 + 7 * c / 8) * (S.card : ℝ) + (c / 4) * (S.card : ℝ)) := by
            gcongr
        _ = (1 / 2 + 9 * c / 16) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
    have hL_wt : ∑ v ∈ S \ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) ≤
        c * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
      have hstep : ∀ v ∈ S \ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 :=
        fun v hv ↦ by
          have hlt : degIn G S v < K := by
            have hv' := (Finset.mem_sdiff.mp hv).2
            simp only [H, Finset.mem_filter, not_and, not_le] at hv'
            exact hv' (Finset.mem_sdiff.mp hv).1
          rw [hterm_cast]
          have hle : (degIn G S v : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hlt.le
          have hle1 : (degIn G S v : ℝ) + 1 ≤ (K : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hlt)
          nlinarith [Nat.cast_nonneg (α := ℝ) (degIn G S v)]
      calc ∑ v ∈ S \ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ)
          ≤ ∑ _v ∈ S \ H, (K : ℝ) ^ 2 := Finset.sum_le_sum hstep
        _ = ((S \ H).card : ℝ) * (K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (c * (epsParam n * (maxDeg G : ℝ))) :=
            mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
              hK2_le (by positivity) (Nat.cast_nonneg _)
        _ = c * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
    have hsum_eq : (typeTwoWeight G S : ℝ) =
        (∑ v ∈ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ)) +
          ∑ v ∈ S \ H, ((degIn G S v * (degIn G S v + 1) / 2 : ℕ) : ℝ) := by
      rw [typeTwoWeight_def, Nat.cast_sum, ← Finset.sum_sdiff hHS, add_comm]
    have hcoeff_le : (1 / 2 + 9 * c / 16 + c) ≤ (2 * c + 1 / 2) := by linarith
    have hfin : (1 / 2 + 9 * c / 16) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) +
        c * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) =
        (1 / 2 + 9 * c / 16 + c) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
    rw [hsum_eq]
    calc _ ≤ (1 / 2 + 9 * c / 16 + c) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
          linarith [hH_wt, hL_wt, hfin]
      _ ≤ (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by
          gcongr

/-- **Refutation of Unrestricted Lemma 8**: without assuming
$S \cap V_\varepsilon(G) = \emptyset$, taking $S = \{v_0\} \cup N_G(v_0)$ for a vertex $v_0$ of
degree $\Delta(G)$ violates $A_2(S) \le (2c + 1/2)\varepsilon \Delta |S|$ with probability
tending to $1$. -/
theorem tendsto_unrestricted_lem5_false_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (sparseGnp c n).real {G : SimpleGraph (Fin n) |
        ∃ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n ∧
          (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) <
            (typeTwoWeight G S : ℝ)})
      atTop (nhds 1) := by
  rw [← holdsWhp_def]
  have hU_s₀ : ∀ᶠ n : ℕ in atTop, friezeKaronskiUpper n + 1 ≤ sZeroThreshold c n := by
    have hlog2_s₀ : Tendsto (fun n : ℕ ↦
        (2 * Real.log (n : ℝ) + 1) / sZeroThreshold c n) atTop (nhds 0) := by
      have hbound : ∀ᶠ n : ℕ in atTop,
          0 ≤ (2 * Real.log (n : ℝ) + 1) / sZeroThreshold c n ∧
            (2 * Real.log (n : ℝ) + 1) / sZeroThreshold c n ≤
              (20 * c / 4) *
                ((2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_epsParam_pos,
          eventually_log_div_log_log_sq_le_eps_fkLower] with n hn3 heps ⟨hll1, hlll1, _⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hth_pos : 0 < thetaParam n := by rw [thetaParam_def]; positivity
        have heps2 : 4 / Real.log (Real.log (n : ℝ)) ≤ (epsParam n) ^ 2 := by
          rw [epsParam_sq hth_pos.le, thetaParam_def]
          calc 4 / Real.log (Real.log (n : ℝ)) = 4 * 1 / Real.log (Real.log (n : ℝ)) := by ring
            _ ≤ 4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) := by
                gcongr
        have hs₀_lb : (n : ℝ) / (5 * c * Real.log (Real.log (n : ℝ))) ≤ sZeroThreshold c n := by
          rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']
          calc (n : ℝ) / (5 * c * Real.log (Real.log (n : ℝ)))
              = (n : ℝ) * (4 / Real.log (Real.log (n : ℝ))) / (20 * c) := by
                field_simp [hc.ne', (by linarith : Real.log (Real.log (n : ℝ)) ≠ 0)]; ring
            _ ≤ (n : ℝ) * (epsParam n) ^ 2 / (20 * c) := by gcongr
        have hs₀_pos : 0 < sZeroThreshold c n := by
          rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
        refine ⟨by positivity, ?_⟩
        calc (2 * Real.log (n : ℝ) + 1) / sZeroThreshold c n
            ≤ (2 * Real.log (n : ℝ) + 1) /
                ((n : ℝ) / (5 * c * Real.log (Real.log (n : ℝ)))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs₀_lb
          _ = (20 * c / 4) *
                ((2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
              field_simp [hn_pos.ne', hc.ne']
              ring
      have hlim : Tendsto (fun n : ℕ ↦
          (20 * c / 4) * ((2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ)))
          atTop (nhds 0) := by
        have hln2 := tendsto_log_pow_div_rpow_zero 2 (a := 1) one_pos
        have h1 : ∀ᶠ n : ℕ in atTop,
            0 ≤ (2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ) ∧
              (2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤
                2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_log_log_pos] with n hn3 hll
          have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
            (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
          have hL_ge1 : 1 ≤ Real.log (n : ℝ) := by
            by_contra! hlt
            exact (Real.log_nonpos hL_pos.le hlt.le).not_gt hll
          refine ⟨by positivity, ?_⟩
          have hmul : (2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) ≤
              2 * (Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 2 := by
            nlinarith
          calc (2 * Real.log (n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / (n : ℝ)
              ≤ (2 * (Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 2) / (n : ℝ) :=
                div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
            _ = 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
                ring
        have hsum : Tendsto (fun n : ℕ ↦
            2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
            atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (hln2.congr fun n ↦ by simp)).add
            (hln2.congr fun n ↦ by simp)
        simpa using (tendsto_const_nhds (x := 20 * c / 4)).mul
          (squeeze_zero' (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2) hsum)
      exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hlim
    filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos,
      eventually_log_log_log_pos,
      (tendsto_order.mp tendsto_thetaParam_zero).2 (1 : ℝ) one_pos,
      (tendsto_order.mp hlog2_s₀).2 1 one_pos, eventually_epsParam_pos] with
      n hn2 hll hlll hth hlt heps
    have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
      by_contra! hlt
      exact (Real.log_nonpos hll.le hlt.le).not_gt hlll
    have hf : friezeKaronskiUpper n ≤ 2 * Real.log (n : ℝ) := by
      rw [friezeKaronskiUpper_def]
      have hr :
          3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ 1 := by
        rw [thetaParam_def] at hth
        have h34 :
            3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) =
              (3 / 4 : ℝ) *
                (4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) := by
          ring
        rw [h34]
        linarith
      calc (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
            (1 + 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
          ≤ (Real.log (n : ℝ) / 1) * (1 + 1) := by gcongr
        _ = 2 * Real.log (n : ℝ) := by ring
    have hs₀_pos : 0 < sZeroThreshold c n := by
      rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
    have h2l : 2 * Real.log (n : ℝ) + 1 ≤ sZeroThreshold c n := ((div_lt_one hs₀_pos).mp hlt).le
    linarith
  refine (holdsWhp_friezeKaronski_maxDeg hc).mono_eventually ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 1, hU_s₀,
    (tendsto_order.mp ((tendsto_const_nhds (x := 2 * c + 1 / 2)).mul tendsto_epsParam_zero)).2
      (1 / 4 : ℝ) (by norm_num)] with n hn1 hF1 hUs heps_lt G ⟨hlo, hhi⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  classical
  obtain ⟨v₀, hv₀⟩ := exists_deg_eq_maxDeg G
  let S : Finset (Fin n) := insert v₀ (G.neighborFinset v₀)
  have hS_card : S.card = maxDeg G + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
      G.card_neighborFinset_eq_degree v₀, ← deg_eq_degree, hv₀]
  have hS_le : (S.card : ℝ) ≤ sZeroThreshold c n := by
    rw [hS_card, Nat.cast_add, Nat.cast_one]
    linarith [hhi, hUs]
  have hdegIn_v₀ : degIn G S v₀ = maxDeg G := by
    rw [degIn_eq_card_filter]
    have hfilt : S.filter (fun u ↦ G.Adj v₀ u) = G.neighborFinset v₀ := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨Or.inr hadj, hadj⟩⟩
    rw [hfilt, G.card_neighborFinset_eq_degree v₀, ← deg_eq_degree, hv₀]
  have hwt_lb : (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) / 2 ≤ (typeTwoWeight G S : ℝ) := by
    have hnat : maxDeg G * (maxDeg G + 1) / 2 ≤ typeTwoWeight G S := by
      rw [typeTwoWeight_def]
      have hv₀S : v₀ ∈ S := Finset.mem_insert_self v₀ _
      have hsingle : degIn G S v₀ * (degIn G S v₀ + 1) / 2 ≤
          ∑ v ∈ S, degIn G S v * (degIn G S v + 1) / 2 :=
        Finset.single_le_sum (f := fun v ↦ degIn G S v * (degIn G S v + 1) / 2)
          (fun _ _ ↦ Nat.zero_le _) hv₀S
      rwa [hdegIn_v₀] at hsingle
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    have hd : 2 ∣ maxDeg G * (maxDeg G + 1) := (Nat.even_mul_succ_self _).two_dvd
    rw [Nat.cast_div hd (by norm_num)] at hcast
    push_cast at hcast
    exact hcast
  have hmax_ge1 : (1 : ℝ) ≤ (maxDeg G : ℝ) := hF1.trans hlo
  have hprod_pos : 0 < (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) := by positivity
  have hlt_rhs : (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) <
      (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) / 2 := by
    rw [hS_card, Nat.cast_add, Nat.cast_one]
    have hcoeff : (2 * c + 1 / 2) * epsParam n < 1 / 2 := by
      simpa using heps_lt.trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    calc (2 * c + 1 / 2) * epsParam n * (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1)
        = ((2 * c + 1 / 2) * epsParam n) * ((maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1)) := by ring
      _ < (1 / 2) * ((maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right hcoeff hprod_pos
      _ = (maxDeg G : ℝ) * ((maxDeg G : ℝ) + 1) / 2 := by ring
  exact ⟨S, hS_le, hlt_rhs.trans_le hwt_lb⟩

/-! ### 2. Equation (4) and Corollary 9 -/

private lemma eventually_large_s_coeff_le_three {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      10 * kZeroParam n * c ^ 3 ≤ 3 * epsParam n * friezeKaronskiLower n ∧
        5 ≤ epsParam n * friezeKaronskiLower n := by
  have hell3_div : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    exact h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_thetaParam_pos,
    eventually_log_div_log_log_sq_le_eps_fkLower,
    (tendsto_order.mp hell3_div).2 (min (3 / (10 * c ^ 3)) (1 / 5)) (by positivity)] with
    n hn2 hth ⟨hll1, hlll1, hL_epsF⟩ hdiv
  set L := Real.log (n : ℝ)
  set ℓ := Real.log L
  set ℓ₃ := Real.log ℓ
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have hdiv_le : ℓ ^ 3 ≤ min (3 / (10 * c ^ 3)) (1 / 5) * L :=
    (div_lt_iff₀ hL_pos).mp hdiv |>.le
  have hk0_le_ell : kZeroParam n ≤ ℓ := by
    rw [kZeroParam_def, epsParam_sq hth.le, thetaParam_def, div_div_eq_mul_div,
      div_le_iff₀ (by positivity)]
    calc 2 * ℓ = ℓ * 2 := mul_comm _ _
      _ ≤ ℓ * (4 * ℓ₃) := by gcongr; linarith
  have h10c3_le : 10 * c ^ 3 * ℓ ≤ 3 * (L / ℓ ^ 2) := by
    have h1 : ℓ ^ 3 ≤ (3 / (10 * c ^ 3)) * L :=
      hdiv_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le)
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (by linarith))]
    calc 10 * c ^ 3 * ℓ * ℓ ^ 2 = (10 * c ^ 3) * ℓ ^ 3 := by ring
      _ ≤ (10 * c ^ 3) * ((3 / (10 * c ^ 3)) * L) := by gcongr
      _ = 3 * L := by field_simp [hc.ne']
  have h5_le : 5 ≤ L / ℓ ^ 2 := by
    have h1 : ℓ ^ 3 ≤ (1 / 5 : ℝ) * L :=
      hdiv_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le)
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
    calc 5 * ℓ ^ 2 ≤ 5 * (ℓ * ℓ ^ 2) := by gcongr; exact le_mul_of_one_le_left (sq_nonneg _) hll1
      _ = 5 * ℓ ^ 3 := by ring
      _ ≤ 5 * ((1 / 5 : ℝ) * L) := by gcongr
      _ = L := by ring
  refine ⟨?_, h5_le.trans hL_epsF⟩
  calc 10 * kZeroParam n * c ^ 3 = 10 * c ^ 3 * kZeroParam n := by ring
    _ ≤ 10 * c ^ 3 * ℓ := by gcongr
    _ ≤ 3 * (L / ℓ ^ 2) := h10c3_le
    _ ≤ 3 * (epsParam n * friezeKaronskiLower n) := by gcongr
    _ = 3 * epsParam n * friezeKaronskiLower n := by ring

private lemma typeTwoPathCount_le_eps_maxDeg_mul_inducedEdgeCount {n : ℕ}
    (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hdisj : Disjoint S (vEpsSet G))
    (heps : 0 ≤ epsParam n) :
    (typeTwoPathCount G S : ℝ) ≤
      epsParam n * (maxDeg G : ℝ) * (inducedEdgeCount G S : ℝ) := by
  have hB_nn : 0 ≤ epsParam n * (maxDeg G : ℝ) := mul_nonneg heps (Nat.cast_nonneg _)
  have hstep : ∀ v ∈ S, ((degIn G S v).choose 2 : ℝ) ≤
      (epsParam n * (maxDeg G : ℝ) / 2) * (degIn G S v : ℝ) := by
    intro v hv
    have hv_not : v ∉ vEpsSet G := Finset.disjoint_left.mp hdisj hv
    have hlt : (deg G v : ℝ) < epsParam n * (maxDeg G : ℝ) :=
      deg_lt_of_notMem_highDegSet (vEpsSet_def G ▸ hv_not)
    have hdeg_le : (degIn G S v : ℝ) ≤ epsParam n * (maxDeg G : ℝ) :=
      (Nat.cast_le.mpr (degIn_le_deg G S v)).trans hlt.le
    have hch_le : ((degIn G S v).choose 2 : ℝ) ≤
        (degIn G S v : ℝ) * (degIn G S v : ℝ) / 2 := by
      have hnat : 2 * (degIn G S v).choose 2 ≤ degIn G S v * degIn G S v := by
        rw [Nat.choose_two_right]
        exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hreal : 2 * ((degIn G S v).choose 2 : ℝ) ≤
          (degIn G S v : ℝ) * (degIn G S v : ℝ) := by exact_mod_cast hnat
      linarith
    calc ((degIn G S v).choose 2 : ℝ)
        ≤ (degIn G S v : ℝ) * (degIn G S v : ℝ) / 2 := hch_le
      _ ≤ (epsParam n * (maxDeg G : ℝ)) * (degIn G S v : ℝ) / 2 := by
          gcongr
      _ = (epsParam n * (maxDeg G : ℝ) / 2) * (degIn G S v : ℝ) := by ring
  rw [typeTwoPathCount_def, Nat.cast_sum]
  calc ∑ v ∈ S, ((degIn G S v).choose 2 : ℝ)
      ≤ ∑ v ∈ S, (epsParam n * (maxDeg G : ℝ) / 2) * (degIn G S v : ℝ) :=
        Finset.sum_le_sum hstep
    _ = (epsParam n * (maxDeg G : ℝ) / 2) * ∑ v ∈ S, (degIn G S v : ℝ) := by
        rw [← Finset.mul_sum]
    _ = (epsParam n * (maxDeg G : ℝ) / 2) * (2 * (inducedEdgeCount G S : ℝ)) := by
        congr 1; exact_mod_cast (two_mul_inducedEdgeCount_eq_sum_degIn G S).symm
    _ = epsParam n * (maxDeg G : ℝ) * (inducedEdgeCount G S : ℝ) := by ring

/-- **Tight Sparse Induced Square-Edge Density Bound**: w.h.p. every vertex subset $S$
disjoint from $W_\varepsilon(G)$ satisfies $e_{G^2}(S) \le 3 \varepsilon \Delta |S|$. -/
theorem holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), Disjoint S (wEpsSet G) →
        (inducedEdgeCount (graphSquare G) S : ℝ) ≤
          3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
  have hall := ((holdsWhp_inducedEdgeCount_le_five_fourths hc).and
    (holdsWhp_typeOnePairSum_le hc)).and
    ((holdsWhp_maxSquareEdgesOfCard_le hc).and (holdsWhp_lower_le_maxDeg hc))
  refine hall.mono_eventually ?_
  filter_upwards [eventually_epsParam_pos, eventually_large_s_coeff_le_three hc] with
    n heps ⟨hcoeff, h5_le⟩ G ⟨⟨h_edg, h_t1⟩, ⟨h_eq1, h_max⟩⟩ S hdisj
  by_cases hSc : (S.card : ℝ) ≤ sZeroThreshold c n
  · have hdecomp : (inducedEdgeCount (graphSquare G) S : ℝ) ≤
        (inducedEdgeCount G S : ℝ) + (typeOnePairSum G S : ℝ) +
          (typeTwoPathCount G S : ℝ) := by
      exact_mod_cast inducedEdgeCount_graphSquare_le_add_typeOnePair_typeTwoPathCount G hdisj
    have hdisj_v : Disjoint S (vEpsSet G) := hdisj.mono_right (vEpsSet_subset_wEpsSet G)
    have h5_max : 5 ≤ epsParam n * (maxDeg G : ℝ) :=
      h5_le.trans (mul_le_mul_of_nonneg_left h_max heps.le)
    have h1 : (inducedEdgeCount G S : ℝ) ≤
        (1 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) :=
      calc (inducedEdgeCount G S : ℝ) ≤ (5 / 4 : ℝ) * (S.card : ℝ) := h_edg S hSc
        _ ≤ ((1 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ))) * (S.card : ℝ) := by
            gcongr; linarith
        _ = (1 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by ring
    have h2 : (typeOnePairSum G S : ℝ) ≤
        (5 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) :=
      (h_t1 S hSc).trans_eq (by ring)
    have h3 : (typeTwoPathCount G S : ℝ) ≤
        (5 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
      have htw := typeTwoPathCount_le_eps_maxDeg_mul_inducedEdgeCount G hdisj_v heps.le
      calc (typeTwoPathCount G S : ℝ)
          ≤ epsParam n * (maxDeg G : ℝ) * (inducedEdgeCount G S : ℝ) := htw
        _ ≤ epsParam n * (maxDeg G : ℝ) * ((5 / 4 : ℝ) * (S.card : ℝ)) := by
            gcongr; exact h_edg S hSc
        _ = (5 / 4 : ℝ) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by ring
    calc (inducedEdgeCount (graphSquare G) S : ℝ)
        ≤ (inducedEdgeCount G S : ℝ) + (typeOnePairSum G S : ℝ) +
            (typeTwoPathCount G S : ℝ) := hdecomp
      _ ≤ (1 / 4 + 5 / 4 + 5 / 4) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
          linarith
      _ ≤ 3 * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
          gcongr; norm_num
      _ = 3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring
  · have hSc_ge : sZeroThreshold c n ≤ (S.card : ℝ) := le_of_not_ge hSc
    have hmax_le : (inducedEdgeCount (graphSquare G) S : ℝ) ≤
        (maxSquareEdgesOfCard G S.card : ℝ) := by
      exact_mod_cast inducedEdgeCount_graphSquare_le_maxSquareEdgesOfCard G S
    have heq1 := h_eq1 S.card hSc_ge
    calc (inducedEdgeCount (graphSquare G) S : ℝ)
        ≤ (maxSquareEdgesOfCard G S.card : ℝ) := hmax_le
      _ ≤ 10 * kZeroParam n * c ^ 3 * (S.card : ℝ) := heq1
      _ ≤ (3 * epsParam n * friezeKaronskiLower n) * (S.card : ℝ) := by gcongr
      _ ≤ (3 * epsParam n * (maxDeg G : ℝ)) * (S.card : ℝ) := by gcongr
      _ = 3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring

/-- **Equation (4)**: w.h.p. every vertex subset $S$ disjoint from $W_\varepsilon(G)$
satisfies $e_{G^2}(S) \le (6 + 2c)\varepsilon \Delta |S|$. -/
theorem holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ∀ S : Finset (Fin n), Disjoint S (wEpsSet G) →
        (inducedEdgeCount (graphSquare G) S : ℝ) ≤
          (6 + 2 * c) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by
  refine (holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three hc).mono_eventually ?_
  filter_upwards [eventually_epsParam_pos] with n heps G hdens S hdisj
  have h3 : (3 : ℝ) ≤ 6 + 2 * c := by linarith
  have hnn : 0 ≤ epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by positivity
  calc (inducedEdgeCount (graphSquare G) S : ℝ)
      ≤ 3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := hdens S hdisj
    _ = 3 * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by ring
    _ ≤ (6 + 2 * c) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 hnn
    _ = (6 + 2 * c) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring

/-- **Corollary 9**: w.h.p. the induced subgraph
$G^2[[n] \setminus W_\varepsilon(G)]$ is
$(\lfloor (6 + 2c)\varepsilon \Delta \rfloor + 1)$-choosable. -/
theorem holdsWhp_isChoosable_induce_compl_wEpsSet {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      ((graphSquare G).induce ((wEpsSet G : Set (Fin n))ᶜ)).IsChoosable
        (⌊(6 + 2 * c) * epsParam n * (maxDeg G : ℝ)⌋₊ + 1)) := by
  refine (holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three hc).mono_eventually ?_
  filter_upwards [eventually_epsParam_pos] with n heps G hdens
  have heq : ⌊2 * (((6 + 2 * c) / 2) * epsParam n * (maxDeg G : ℝ))⌋₊ + 1 =
      ⌊(6 + 2 * c) * epsParam n * (maxDeg G : ℝ)⌋₊ + 1 := by
    congr 2; ring
  rw [← heq]
  refine isChoosable_of_hereditary_edge_bound fun T ↦ ?_
  classical
  let subCompl : Set (Fin n) := (wEpsSet G : Set (Fin n))ᶜ
  let S : Finset (Fin n) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_card : S.card = T.card := Finset.card_map _
  have hS_disj : Disjoint S (wEpsSet G) := Finset.disjoint_left.mpr fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  let hiso : ((graphSquare G).induce subCompl).induce (T : Set subCompl) ≃g
      (graphSquare G).induce (S : Set (Fin n)) :=
    { toFun := fun z ↦ ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      invFun := fun w ↦
        have hw_not : w.1 ∉ (wEpsSet G : Set (Fin n)) :=
          Finset.disjoint_left.mp hS_disj w.2
        have hw_mem : (⟨w.1, hw_not⟩ : subCompl) ∈ T := by
          obtain ⟨y, hyT, hyw⟩ := Finset.mem_map.mp w.2
          have : (⟨w.1, hw_not⟩ : subCompl) = y := Subtype.ext hyw.symm
          exact this ▸ hyT
        ⟨⟨w.1, hw_not⟩, hw_mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hedge_eq :
      inducedEdgeCount ((graphSquare G).induce subCompl) T =
        inducedEdgeCount (graphSquare G) S := by
    rw [inducedEdgeCount_eq_ncard_edgeSet, inducedEdgeCount_eq_ncard_edgeSet,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr hiso.mapEdgeSet
  rw [hedge_eq, ← hS_card]
  have h3 : (3 : ℝ) ≤ (6 + 2 * c) / 2 := by linarith
  have hnn : 0 ≤ epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by positivity
  calc (inducedEdgeCount (graphSquare G) S : ℝ)
      ≤ 3 * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := hdens S hS_disj
    _ = 3 * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) := by ring
    _ ≤ ((6 + 2 * c) / 2) * (epsParam n * (maxDeg G : ℝ) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 hnn
    _ = ((6 + 2 * c) / 2) * epsParam n * (maxDeg G : ℝ) * (S.card : ℝ) := by ring

end Papers.arxiv_2312_03563
