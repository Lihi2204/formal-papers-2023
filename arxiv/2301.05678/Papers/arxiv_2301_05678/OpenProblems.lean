module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGeneralizedTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2301_05678.Hypergraphs
public import Papers.arxiv_2301_05678.ZykovBasic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.MoonMoser
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization

/-!
# Localized Open Problems: Frohmader, Circumference, and Hypergraph Edge Bounds

Section 6 ("Open Problems", `version2.tex` lines 747–795) of Kirsch and Nir (`arXiv:2301.05678v2`)
under standard Lean axioms: Conjecture 6.1 (`LocalizedFrohmaderBound`, `2 ≤ t`), Definition 6.2
(`cliqueMaxCycleLength`), Conjectures 6.3–6.4 (`LocalizedCycleOrderBound`,
`LocalizedCycleSizeBound`, `3 ≤ t`, `CycleCliqueWellDefined` at `t = 2`, $K_1$ and
$K_3 \sqcup K_3$ counterexamples, `bowtieGraph` attainment), and Conjecture 6.5
(`LocalizedHypergraphEdgeBound`, `1 ≤ i < q ≤ t`).
-/
public section
namespace Papers.arxiv_2301_05678
open Finset SimpleGraph

private lemma strictAntiOn_nat_Ici_of_succ_lt {f : ℕ → ℝ} {t : ℕ}
    (hstep : ∀ k, t ≤ k → f (k + 1) < f k) : StrictAntiOn f (Set.Ici t) := by
  intro a ha b hb hab; have hat : t ≤ a := ha; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab ha hb; induction d with
  | zero => simpa using hstep a hat
  | succ d ih => rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
                 exact (hstep (a + d + 1) (by omega)).trans ih
private lemma choose_succ_mul_sub_eq {t k : ℕ} (htk : t ≤ k) :
    ((k + 1).choose t : ℝ) * ((k : ℝ) + 1 - (t : ℝ)) = ((k : ℝ) + 1) * (k.choose t : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le htk)
  have h2 := Nat.choose_mul_factorial_mul_factorial htk
  rw [show k + 1 - t = (k - t) + 1 by omega, Nat.factorial_succ (k - t),
    Nat.factorial_succ k] at h1
  have hnat := Nat.mul_right_cancel (Nat.mul_pos t.factorial_pos (k - t).factorial_pos) (show
    ((k + 1).choose t * (k - t + 1)) * (t.factorial * (k - t).factorial) =
      ((k + 1) * k.choose t) * (t.factorial * (k - t).factorial) by nlinarith)
  have hc : (((k + 1).choose t * (k - t + 1) : ℕ) : ℝ) = (((k + 1) * k.choose t : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub htk] at hc; linarith
/-! ### 1. Localized Frohmader Problem (Conjecture 6.1) -/
/-- Auxiliary Frohmader clique weight $\binom{k}{2}^{t / 2} / \binom{k}{t}$. -/
noncomputable def frohmaderAuxWeight (t k : ℕ) : ℝ :=
  (k.choose 2 : ℝ) ^ ((t : ℝ) / 2) / k.choose t
/-- Definitional unfolding of `frohmaderAuxWeight`. -/
theorem frohmaderAuxWeight_def (t k : ℕ) :
    frohmaderAuxWeight t k = ((k.choose 2 : ℝ) ^ ((t : ℝ) / 2)) / (k.choose t : ℝ) := by rfl
/-- Localized Frohmader clique weight $\binom{\alpha_G(T)}{2}^{t/2} / \binom{\alpha_G(T)}{t}$. -/
noncomputable def frohmaderEdgeWeight {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (T : Finset V) : ℝ := frohmaderAuxWeight t (cliqueMaxCliqueSize G T)
/-- Definitional unfolding of `frohmaderEdgeWeight`. -/
theorem frohmaderEdgeWeight_def {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    frohmaderEdgeWeight G t T = (((cliqueMaxCliqueSize G T).choose 2 : ℝ) ^ ((t : ℝ) / 2)) /
      ((cliqueMaxCliqueSize G T).choose t : ℝ) := by rfl
private lemma frohmaderAuxWeight_pos {t k : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) :
    0 < frohmaderAuxWeight t k := frohmaderAuxWeight_def t k ▸ div_pos
  (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (ht.trans htk))) _)
  (Nat.cast_pos.mpr (Nat.choose_pos htk))
private lemma frohmaderAuxWeight_two {k : ℕ} (hk : 2 ≤ k) : frohmaderAuxWeight 2 k = 1 := by
  rw [frohmaderAuxWeight_def, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
/-- Positivity of `frohmaderEdgeWeight` on every `t`-clique (`2 ≤ t`). -/
theorem frohmaderEdgeWeight_pos_of_mem_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {T : Finset V}
    (hT : T ∈ G.cliqueFinset t) : 0 < frohmaderEdgeWeight G t T :=
  frohmaderAuxWeight_pos ht (le_cliqueMaxCliqueSize_self (mem_cliqueFinset_iff.mp hT))
private lemma pow_mul_sq_lt_pow_of_three_le {t k : ℕ} (ht : 3 ≤ t) (htk : t ≤ k) :
    ((k : ℝ) + 1) ^ (t - 2) * ((k : ℝ) + 1 - (t : ℝ)) ^ 2 < ((k : ℝ) - 1) ^ t := by
  induction t, ht using Nat.le_induction with
  | base => have hk : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
            push_cast; nlinarith [sq_nonneg ((k : ℝ) - 3)]
  | succ t ht ih =>
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht.trans (by omega : t ≤ k)
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have htk' : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast htk
    have hstep1 := mul_lt_mul_of_pos_right (ih (by omega)) (by linarith : (0 : ℝ) < (k : ℝ) - 1)
    rw [← pow_succ] at hstep1
    have hquad : ((k : ℝ) + 1) * ((k : ℝ) - (t : ℝ)) ^ 2 ≤
        ((k : ℝ) + 1 - (t : ℝ)) ^ 2 * ((k : ℝ) - 1) := by
      nlinarith [show ((k : ℝ) + 1 - (t : ℝ)) ^ 2 * ((k : ℝ) - 1) -
        ((k : ℝ) + 1) * ((k : ℝ) - (t : ℝ)) ^ 2 =
        2 * ((k : ℝ) - (t : ℝ)) * ((t : ℝ) - 1) + ((k : ℝ) - 1) by ring]
    have hmul := mul_le_mul_of_nonneg_left hquad
      (pow_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) (t - 2))
    linarith [show ((k : ℝ) + 1) ^ (t + 1 - 2) * ((k : ℝ) + 1 - ((t + 1 : ℕ) : ℝ)) ^ 2 =
      ((k : ℝ) + 1) ^ (t - 2) * (((k : ℝ) + 1) * ((k : ℝ) - (t : ℝ)) ^ 2) by
      rw [show t + 1 - 2 = (t - 2) + 1 by omega, pow_succ]; push_cast; ring]
/-- For `3 ≤ t`, `frohmaderAuxWeight t` is strictly decreasing on `{k : ℕ | t ≤ k}`. -/
theorem strictAntiOn_frohmaderAuxWeight {t : ℕ} (ht : 3 ≤ t) :
    StrictAntiOn (frohmaderAuxWeight t) (Set.Ici t) := by
  refine strictAntiOn_nat_Ici_of_succ_lt fun k htk ↦ ?_
  suffices hsq : frohmaderAuxWeight t (k + 1) ^ 2 < frohmaderAuxWeight t k ^ 2 by
    nlinarith [sq_nonneg (frohmaderAuxWeight t (k + 1) - frohmaderAuxWeight t k),
      frohmaderAuxWeight_pos (by omega) htk,
      frohmaderAuxWeight_pos (by omega) (Nat.le_succ_of_le htk)]
  have hrp (m : ℕ) : (((m.choose 2 : ℝ) ^ ((t : ℝ) / 2)) ^ (2 : ℕ)) = (m.choose 2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (t : ℝ) / 2 * ((2 : ℕ) : ℝ) = (t : ℝ) by norm_num, Real.rpow_natCast]
  rw [frohmaderAuxWeight_def, frohmaderAuxWeight_def, div_pow, div_pow, hrp, hrp]
  have hd1 := pow_pos (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (Nat.le_succ_of_le htk))) 2
  have hd2 := pow_pos (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos htk)) 2
  rw [div_lt_div_iff₀ hd1 hd2]
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht.trans htk
  have htk_real : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
  have hc2b := choose_succ_mul_sub_eq (show 2 ≤ k by omega)
  rw [show (k : ℝ) + 1 - ((2 : ℕ) : ℝ) = (k : ℝ) - 1 by push_cast; ring] at hc2b
  have hc2 := congrArg (· ^ t) hc2b; rw [mul_pow, mul_pow] at hc2
  have hct := congrArg (· ^ 2) (choose_succ_mul_sub_eq htk); rw [mul_pow, mul_pow] at hct
  have hmp := mul_lt_mul_of_pos_left (pow_mul_sq_lt_pow_of_three_le ht htk)
    (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ k))) t) hd2)
      (pow_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1) 2))
  refine lt_of_mul_lt_mul_right ?_ (mul_pos (pow_pos (by linarith : (0 : ℝ) < (k : ℝ) - 1) t)
    (pow_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1 - (t : ℝ)) 2)).le
  have hsp : ((k : ℝ) + 1) ^ t = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ (t - 2) := by
    rw [← pow_add, show 2 + (t - 2) = t by omega]
  have hLHS : ((k + 1).choose 2 : ℝ) ^ t * (k.choose t : ℝ) ^ 2 *
      (((k : ℝ) - 1) ^ t * ((k : ℝ) + 1 - (t : ℝ)) ^ 2) =
      ((k.choose 2 : ℝ) ^ t * (k.choose t : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) *
        (((k : ℝ) + 1) ^ (t - 2) * ((k : ℝ) + 1 - (t : ℝ)) ^ 2) := by
    linear_combination ((k.choose t : ℝ) ^ 2 * ((k : ℝ) + 1 - (t : ℝ)) ^ 2) * hc2 +
      ((k.choose 2 : ℝ) ^ t * (k.choose t : ℝ) ^ 2 * ((k : ℝ) + 1 - (t : ℝ)) ^ 2) * hsp
  have hRHS : (k.choose 2 : ℝ) ^ t * ((k + 1).choose t : ℝ) ^ 2 *
      (((k : ℝ) - 1) ^ t * ((k : ℝ) + 1 - (t : ℝ)) ^ 2) =
      ((k.choose 2 : ℝ) ^ t * (k.choose t : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) * ((k : ℝ) - 1) ^ t := by
    linear_combination ((k.choose 2 : ℝ) ^ t * ((k : ℝ) - 1) ^ t) * hct
  rw [hLHS, hRHS]; exact hmp
private lemma antitoneOn_frohmaderAuxWeight {t : ℕ} (ht : 2 ≤ t) :
    AntitoneOn (frohmaderAuxWeight t) (Set.Ici t) := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · intro a ha b hb _; rw [frohmaderAuxWeight_two ha, frohmaderAuxWeight_two hb]
  · exact (strictAntiOn_frohmaderAuxWeight ht3).antitoneOn
/-- Predicate for the localized Frohmader upper bound on `t`-clique sums (`2 ≤ t`). -/
def LocalizedFrohmaderBound (t : ℕ) : Prop :=
  2 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∑ T ∈ G.cliqueFinset t, frohmaderEdgeWeight G t T ≤ (#G.edgeFinset : ℝ) ^ ((t : ℝ) / 2)
/-- Equivalence form of `LocalizedFrohmaderBound`. -/
@[simp] theorem localizedFrohmaderBound_iff {t : ℕ} :
    LocalizedFrohmaderBound t ↔
      (2 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∑ T ∈ G.cliqueFinset t, frohmaderEdgeWeight G t T ≤
          (#G.edgeFinset : ℝ) ^ ((t : ℝ) / 2)) := by rfl
/-- Unconditional base case `LocalizedFrohmaderBound 2`. -/
theorem localizedFrohmaderBound_two : LocalizedFrohmaderBound 2 := by
  intro _ n G _
  rw [sum_congr rfl fun T hT ↦ show frohmaderEdgeWeight G 2 T = 1 from
        frohmaderAuxWeight_two (le_cliqueMaxCliqueSize_self (mem_cliqueFinset_iff.mp hT)),
    sum_const, ← SimpleGraph.copyCount_top_eq_card_cliqueFinset, G.copyCount_top_fin_two,
    nsmul_eq_mul, mul_one, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
/-- Complete graphs `⊤ : SimpleGraph V` (`2 ≤ t ≤ card V`) attain equality. -/
theorem sum_frohmaderEdgeWeight_top {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    (ht : 2 ≤ t) (htn : t ≤ Fintype.card V) :
    ∑ T ∈ (⊤ : SimpleGraph V).cliqueFinset t, frohmaderEdgeWeight (⊤ : SimpleGraph V) t T =
      (#(⊤ : SimpleGraph V).edgeFinset : ℝ) ^ ((t : ℝ) / 2) := by
  have _ := ht; have hpos := Nat.cast_ne_zero (R := ℝ).mpr (Nat.choose_pos htn).ne'
  have hedge : #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
    rw [← (⊤ : SimpleGraph V).copyCount_top_fin_two,
      SimpleGraph.copyCount_top_eq_card_cliqueFinset, PaperLib.SimpleGraph.card_cliqueFinset_top]
  rw [sum_congr rfl fun T _ ↦ by rw [frohmaderEdgeWeight_def, cliqueMaxCliqueSize_top],
    sum_const, PaperLib.SimpleGraph.card_cliqueFinset_top, hedge, nsmul_eq_mul]
  field_simp
/-- `LocalizedFrohmaderBound t` implies Frohmader's $K_{r+1}$-free $m$-edge clique bound. -/
theorem card_cliqueFinset_le_of_localizedFrohmaderBound {n t r : ℕ}
    (hconj : LocalizedFrohmaderBound t) (ht : 2 ≤ t) (htr : t ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : G.CliqueFree (r + 1)) :
    (#(G.cliqueFinset t) : ℝ) ≤
      ((#G.edgeFinset : ℝ) / (r.choose 2 : ℝ)) ^ ((t : ℝ) / 2) * (r.choose t : ℝ) := by
  have hr2_pos : 0 < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (ht.trans htr))
  have hrt_pos : 0 < (r.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htr)
  have hlow (T : Finset (Fin n)) (hT : T ∈ G.cliqueFinset t) :
      frohmaderAuxWeight t r ≤ frohmaderEdgeWeight G t T :=
    antitoneOn_frohmaderAuxWeight ht
      (Set.mem_Ici.mpr (le_cliqueMaxCliqueSize_self (mem_cliqueFinset_iff.mp hT)))
      (Set.mem_Ici.mpr htr) (cliqueMaxCliqueSize_le_of_cliqueFree hfree T)
  have hsum := (by rw [sum_const, nsmul_eq_mul] :
    (#(G.cliqueFinset t) : ℝ) * frohmaderAuxWeight t r =
      ∑ _T ∈ G.cliqueFinset t, frohmaderAuxWeight t r).trans_le
    ((sum_le_sum hlow).trans (hconj ht n G))
  rw [Real.div_rpow (Nat.cast_nonneg _) hr2_pos.le, div_mul_eq_mul_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hr2_pos _)]
  rw [frohmaderAuxWeight_def, ← mul_div_assoc, div_le_iff₀ hrt_pos] at hsum; linarith
/-! ### 2. Maximum Containing Cycle Length $\gamma_G(T)$ (Definition 6.2) -/
/-- The localized maximum cycle length $\gamma_G(T)$ over cycle subgraphs containing `T`. -/
noncomputable def cliqueMaxCycleLength {V : Type*} (G : SimpleGraph V) (T : Finset V) : ℕ :=
  sSup {k | 3 ≤ k ∧ ∃ S : G.Subgraph, Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set V) ⊆ S.verts}
/-- Definitional unfolding of `cliqueMaxCycleLength`. -/
theorem cliqueMaxCycleLength_def {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxCycleLength G T = sSup {k | 3 ≤ k ∧ ∃ S : G.Subgraph,
      Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by rfl
/-- Walk-cycle characterization of `cliqueMaxCycleLength` via simple cycles containing `T`. -/
theorem cliqueMaxCycleLength_eq_sSup_isCycle {V : Type*} (G : SimpleGraph V) (T : Finset V) :
    cliqueMaxCycleLength G T = sSup {k : ℕ | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      p.length = k ∧ ∀ x ∈ T, x ∈ p.support} := by
  rw [cliqueMaxCycleLength_def]; congr 1; ext k; constructor
  · rintro ⟨hk, S, ⟨e⟩, hTS⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 3 m] at e ⊢; let f : Copy (cycleGraph (m + 3)) G := S.coeCopy.comp e.toCopy
    refine ⟨f 0, (cycleGraph.cycle m).map f.toHom,
      cycleGraph.isCycle_cycle.map f.injective, by simp [cycleGraph.length_cycle], fun x hx ↦ ?_⟩
    rw [Walk.support_map, List.mem_map]
    exact ⟨e.symm ⟨x, hTS hx⟩, cycleGraph.mem_support_cycle _,
      by change (e (e.symm ⟨x, hTS hx⟩)).1 = x; rw [e.apply_symm_apply]⟩
  · rintro ⟨v, p, hp, rfl, hTp⟩
    have key {i j : Fin p.length} (h : (j - i).val = 1) : G.Adj (p.getVert i) (p.getVert j) := by
      rcases Nat.lt_or_ge j i with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        rw [show (i : ℕ) = p.length - 1 by omega, show (j : ℕ) = 0 by omega, Walk.getVert_zero]
        exact p.adj_penultimate hp.not_nil
      · rw [Fin.sub_val_of_le hij] at h
        rw [show (j : ℕ) = (i : ℕ) + 1 by omega]; exact p.adj_getVert_succ i.2
    let f : Copy (cycleGraph p.length) G :=
      ⟨⟨(p.getVert ·), fun hij ↦ (cycleGraph_adj'.mp hij).elim (fun h ↦ (key h).symm) key⟩,
        fun i j hij ↦ Fin.ext (hp.getVert_injOn'
          (show (i : ℕ) ≤ p.length - 1 by omega) (show (j : ℕ) ≤ p.length - 1 by omega) hij)⟩
    refine ⟨hp.three_le_length, f.toSubgraph, ⟨f.isoToSubgraph⟩, fun x hx ↦ ?_⟩
    obtain ⟨m, hget, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hTp x hx)
    rcases eq_or_lt_of_le hm_le with rfl | hlt
    · refine ⟨⟨0, by linarith [hp.three_le_length]⟩, trivial, ?_⟩
      change p.getVert 0 = x; rw [Walk.getVert_zero, ← p.getVert_length, hget]
    · exact ⟨⟨m, hlt⟩, trivial, hget⟩
private lemma bddAbove_cliqueMaxCycleLength_set {V : Type*} [Finite V] (G : SimpleGraph V)
    (T : Finset V) : BddAbove {k | 3 ≤ k ∧ ∃ S : G.Subgraph,
      Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} := by
  let _ := Fintype.ofFinite V; exact ⟨Fintype.card V, fun k ⟨_, S, ⟨e⟩, _⟩ ↦ by
    simpa using Fintype.card_le_of_injective (S.coeCopy.comp e.toCopy)
      (S.coeCopy.comp e.toCopy).injective⟩
/-- Every `t`-clique `T` (`3 ≤ t`) in a finite graph satisfies `t ≤ cliqueMaxCycleLength G T`. -/
theorem le_cliqueMaxCycleLength_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (ht : 3 ≤ t) (hT : G.IsNClique t T) : t ≤ cliqueMaxCycleLength G T := by
  rw [cliqueMaxCycleLength_def]; refine le_csSup (bddAbove_cliqueMaxCycleLength_set G T) ⟨ht, ?_⟩
  let eT : Fin t ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT.card_eq])).symm
  let f : Copy (cycleGraph t) G :=
    ⟨⟨fun i ↦ (eT i).1, fun hij ↦
        hT.isClique (eT _).2 (eT _).2 (Subtype.coe_ne_coe.mpr (eT.injective.ne hij.ne))⟩,
      fun _ _ hEq ↦ eT.injective (Subtype.ext hEq)⟩
  refine ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, fun x hx ↦ ⟨eT.symm ⟨x, hx⟩, trivial, ?_⟩⟩
  change (eT (eT.symm ⟨x, hx⟩)).1 = x; rw [eT.apply_symm_apply]
/-- On `⊤ : SimpleGraph V` (`3 ≤ Fintype.card V`), `cliqueMaxCycleLength ⊤ T = Fintype.card V`. -/
@[simp] theorem cliqueMaxCycleLength_top {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V)
    (T : Finset V) : cliqueMaxCycleLength (⊤ : SimpleGraph V) T = Fintype.card V := by
  rw [cliqueMaxCycleLength_def]; let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Copy (cycleGraph (Fintype.card V)) (⊤ : SimpleGraph V) :=
    ⟨⟨eV, fun hij ↦ eV.injective.ne hij.ne⟩, eV.injective⟩
  have hmem : Fintype.card V ∈ {k | 3 ≤ k ∧ ∃ S : (⊤ : SimpleGraph V).Subgraph,
      Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set V) ⊆ S.verts} :=
    ⟨hV, f.toSubgraph, ⟨f.isoToSubgraph⟩, fun x _ ↦ ⟨eV.symm x, trivial, eV.apply_symm_apply x⟩⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ fun k ⟨_, S, ⟨e⟩, _⟩ ↦ ?_)
    (le_csSup (bddAbove_cliqueMaxCycleLength_set _ T) hmem)
  simpa using Fintype.card_le_of_injective (S.coeCopy.comp e.toCopy)
    (S.coeCopy.comp e.toCopy).injective
/-! ### 3. Localized Cycle-Order and Cycle-Size Problems (Conjectures 6.3 and 6.4) -/
/-- Auxiliary cycle-order weight `(k - 1) / k.choose t`. -/
noncomputable def cycleOrderAuxWeight (t k : ℕ) : ℝ := ((k : ℝ) - 1) / (k.choose t : ℝ)
/-- Definitional unfolding of `cycleOrderAuxWeight`. -/
theorem cycleOrderAuxWeight_def (t k : ℕ) :
    cycleOrderAuxWeight t k = ((k : ℝ) - 1) / (k.choose t : ℝ) := by rfl
/-- Localized cycle-order weight $c_G(T) = (\gamma_G(T) - 1) / \binom{\gamma_G(T)}{t}$. -/
noncomputable def cycleOrderWeight {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) : ℝ :=
  cycleOrderAuxWeight t (cliqueMaxCycleLength G T)
/-- Definitional unfolding of `cycleOrderWeight`. -/
theorem cycleOrderWeight_def {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    cycleOrderWeight G t T = cycleOrderAuxWeight t (cliqueMaxCycleLength G T) := by rfl
/-- Auxiliary cycle-size weight `k.choose 2 / k.choose t`. -/
noncomputable def cycleSizeAuxWeight (t k : ℕ) : ℝ := (k.choose 2 : ℝ) / (k.choose t : ℝ)
/-- Definitional unfolding of `cycleSizeAuxWeight`. -/
theorem cycleSizeAuxWeight_def (t k : ℕ) :
    cycleSizeAuxWeight t k = (k.choose 2 : ℝ) / (k.choose t : ℝ) := by rfl
/-- Localized cycle-size weight $c'_G(T) = \binom{\gamma_G(T)}{2} / \binom{\gamma_G(T)}{t}$. -/
noncomputable def cycleSizeWeight {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) : ℝ :=
  cycleSizeAuxWeight t (cliqueMaxCycleLength G T)
/-- Definitional unfolding of `cycleSizeWeight`. -/
theorem cycleSizeWeight_def {V : Type*} (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    cycleSizeWeight G t T = cycleSizeAuxWeight t (cliqueMaxCycleLength G T) := by rfl
/-- Positivity of `cycleOrderWeight` and `cycleSizeWeight` on `t`-cliques for `3 ≤ t`. -/
theorem choose_cliqueMaxCycleLength_pos_of_isNClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} {T : Finset V} (ht : 3 ≤ t) (hT : G.IsNClique t T) :
    0 < (cliqueMaxCycleLength G T).choose t ∧
      0 < cycleOrderWeight G t T ∧ 0 < cycleSizeWeight G t T := by
  have hle := le_cliqueMaxCycleLength_of_isNClique ht hT; have hc_pos := Nat.choose_pos hle
  have hk3 : (3 : ℝ) ≤ (cliqueMaxCycleLength G T : ℝ) := by exact_mod_cast ht.trans hle
  exact ⟨hc_pos, cycleOrderWeight_def G t T ▸ cycleOrderAuxWeight_def t _ ▸
      div_pos (by linarith) (Nat.cast_pos.mpr hc_pos),
    cycleSizeWeight_def G t T ▸ cycleSizeAuxWeight_def t _ ▸
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr hc_pos)⟩
/-- For `2 ≤ t`, `cycleOrderAuxWeight t` is strictly decreasing on `Set.Ici t`. -/
theorem strictAntiOn_cycleOrderAuxWeight {t : ℕ} (ht : 2 ≤ t) :
    StrictAntiOn (cycleOrderAuxWeight t) (Set.Ici t) := by
  refine strictAntiOn_nat_Ici_of_succ_lt fun k htk ↦ ?_
  rw [cycleOrderAuxWeight_def, cycleOrderAuxWeight_def]
  have h1 := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (Nat.le_succ_of_le htk))
  have h2 := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos htk)
  rw [div_lt_div_iff₀ h1 h2]; have hct := choose_succ_mul_sub_eq htk
  push_cast; refine lt_of_mul_lt_mul_right ?_
    (by linarith [show (t : ℝ) ≤ k by exact_mod_cast htk] : (0 : ℝ) ≤ (k : ℝ) + 1 - (t : ℝ))
  have hdiff : ((k : ℝ) - 1) * ((k + 1).choose t : ℝ) * ((k : ℝ) + 1 - (t : ℝ)) -
      ((k : ℝ) + 1 - 1) * (k.choose t : ℝ) * ((k : ℝ) + 1 - (t : ℝ)) =
      ((k : ℝ) * ((t : ℝ) - 1) - 1) * (k.choose t : ℝ) := by
    linear_combination ((k : ℝ) - 1) * hct
  linarith [mul_pos (by nlinarith [(show (2 : ℝ) ≤ k by exact_mod_cast ht.trans htk),
    (show (2 : ℝ) ≤ t by exact_mod_cast ht)] : 0 < (k : ℝ) * ((t : ℝ) - 1) - 1) h2]
/-- Specialization of `strictAntiOn_cycleOrderAuxWeight` at `t = 2` on `Set.Ici 3`. -/
theorem strictAntiOn_cycleOrderAuxWeight_two_Ici_three :
    StrictAntiOn (cycleOrderAuxWeight 2) (Set.Ici 3) :=
  (strictAntiOn_cycleOrderAuxWeight le_rfl).mono fun _ hk ↦
    Set.mem_Ici.mpr (le_trans (by omega : 2 ≤ 3) (Set.mem_Ici.mp hk))
/-- For `3 ≤ t`, `cycleSizeAuxWeight t` is strictly decreasing on `Set.Ici t`. -/
theorem strictAntiOn_cycleSizeAuxWeight {t : ℕ} (ht : 3 ≤ t) :
    StrictAntiOn (cycleSizeAuxWeight t) (Set.Ici t) := by
  refine strictAntiOn_nat_Ici_of_succ_lt fun k htk ↦ ?_
  rw [cycleSizeAuxWeight_def, cycleSizeAuxWeight_def]
  have h1 := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (Nat.le_succ_of_le htk))
  have h2 := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos htk)
  have hc2_pos := Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos (by omega : 2 ≤ k))
  rw [div_lt_div_iff₀ h1 h2]; have hc2 := choose_succ_mul_sub_eq (show 2 ≤ k by omega)
  rw [show (k : ℝ) + 1 - ((2 : ℕ) : ℝ) = (k : ℝ) - 1 by push_cast; ring] at hc2
  have hct := choose_succ_mul_sub_eq htk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht.trans htk
  refine lt_of_mul_lt_mul_right ?_ (mul_nonneg (by linarith)
    (by linarith [show (t : ℝ) ≤ k by exact_mod_cast htk]) :
    (0 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) + 1 - (t : ℝ)))
  have hdiff : (k.choose 2 : ℝ) * ((k + 1).choose t : ℝ) *
      (((k : ℝ) - 1) * ((k : ℝ) + 1 - (t : ℝ))) -
      ((k + 1).choose 2 : ℝ) * (k.choose t : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) + 1 - (t : ℝ))) =
      (k.choose 2 : ℝ) * (k.choose t : ℝ) * ((k : ℝ) + 1) * ((t : ℝ) - 2) := by
    linear_combination ((k.choose 2 : ℝ) * ((k : ℝ) - 1)) * hct -
      ((k.choose t : ℝ) * ((k : ℝ) + 1 - (t : ℝ))) * hc2
  linarith [mul_pos (mul_pos (mul_pos hc2_pos h2) (by linarith : 0 < (k : ℝ) + 1))
    (by linarith [show (3 : ℝ) ≤ t by exact_mod_cast ht] : 0 < (t : ℝ) - 2)]
private lemma isClique_connected_and_not_isCutVertex {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hne : B.Nonempty) (hcl : G.IsClique B) :
    (G.induce B).Connected ∧ ∀ v, ¬(G.induce B).IsCutVertex v := by
  classical
  have _ : Nonempty ↥B := hne.to_subtype
  refine ⟨Connected.mk fun u v ↦ if huv : u = v then huv ▸ .rfl
      else Adj.reachable (hcl u.2 v.2 (Subtype.coe_ne_coe.mpr huv)),
    SimpleGraph.not_isCutVertex_induce_of_exists_walk fun x _ a ha b hb hax hbx ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; exact ⟨.nil, fun y hy ↦ Walk.mem_support_nil_iff.mp hy ▸ ⟨ha, hax⟩⟩
  · refine ⟨(hcl ha hb hab).toWalk, fun y hy ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    exact hy.elim (fun h ↦ h ▸ ⟨ha, hax⟩) (fun h ↦ h ▸ ⟨hb, hbx⟩)
private lemma cliqueMaxCycleLength_le_of_isBlock_ncard_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : ℕ} (hblk : ∀ B : Set V, G.IsBlock B → B.ncard ≤ c) (T : Finset V) :
    cliqueMaxCycleLength G T ≤ c := by
  classical
  let _ := Fintype.ofFinite V; rw [cliqueMaxCycleLength_eq_sSup_isCycle]
  by_cases hne : {k : ℕ | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = k ∧
      ∀ x ∈ T, x ∈ p.support}.Nonempty
  · refine csSup_le hne fun k ⟨v, p, hp, hlen_eq, _⟩ ↦ ?_
    subst hlen_eq; have hvc : (G.induce p.toSubgraph.verts).IsVertexConnected 2 :=
      hp.isVertexConnected_two_toSubgraph.mono fun _ _ hxy ↦ p.toSubgraph.adj_sub hxy
    rw [SimpleGraph.isVertexConnected_two_iff] at hvc
    obtain ⟨B, hB, hsub⟩ := SimpleGraph.exists_isBlock_superset hvc.2.1 hvc.2.2
    have hsub_fin : (p.support.tail.toFinset : Set V) ⊆ B := fun x hx ↦
      hsub (p.mem_verts_toSubgraph.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
    have hlen : p.length = (p.support.tail.toFinset : Set V).ncard := by
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
        Walk.length_support]; omega
    exact hlen ▸ (Set.ncard_le_ncard hsub_fin).trans (hblk B hB)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le c
private lemma fiberClique_blocks_and_cycleLength {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj] (π : V → α)
    (hadj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ π u = π v)
    (hcard : ∀ u : V, #(univ.filter (fun w ↦ π w = π u)) = 3) :
    (∀ {u v : V}, G.Reachable u v → π u = π v) ∧
      (∀ B : Set V, G.IsBlock B → G.IsClique B ∧ B.ncard = 3) ∧
      (∀ T ∈ G.cliqueFinset 3, cliqueMaxCycleLength G T = 3) := by
  have hreach : ∀ {u v : V}, G.Reachable u v → π u = π v := by
    rintro u v ⟨p⟩; induction p with
    | nil => rfl
    | cons h _ ih => exact ((hadj _ _).mp h).2.trans ih
  let FFin (u : V) : Finset V := univ.filter (fun w ↦ π w = π u)
  have hF_cl (u : V) : G.IsClique (FFin u : Set V) := fun _ hu _ hv hne ↦
    (hadj _ _).mpr ⟨hne, (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  have hblocks (B : Set V) (hB : G.IsBlock B) : G.IsClique B ∧ B.ncard = 3 := by
    obtain ⟨u, hu⟩ := hB.nonempty
    have hcov := isClique_connected_and_not_isCutVertex (G := G) (B := FFin u)
      ⟨u, by simp [FFin]⟩ (hF_cl u)
    have hsub : B ⊆ (FFin u : Set V) := fun v hv ↦ by
      obtain ⟨p⟩ := hB.connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩
      simpa [FFin] using (hreach ⟨p.map (Embedding.induce B).toHom⟩).symm
    rw [hB.eq_of_subset hcov.1 hcov.2 hsub]; exact ⟨hF_cl u, Set.ncard_coe_finset _ ▸ hcard u⟩
  exact ⟨hreach, hblocks, fun T hT ↦
    le_antisymm (cliqueMaxCycleLength_le_of_isBlock_ncard_le (fun B hB ↦ (hblocks B hB).2.le) T)
      (le_cliqueMaxCycleLength_of_isNClique le_rfl (mem_cliqueFinset_iff.mp hT))⟩
/-- Bridge counterexample at `t = 2` on `K₂`: `Set.univ` is the unique block and a `2`-clique,
yet `cliqueMaxCycleLength K₂ univ = 0` and both totalized sums vanish (`0 < 1`). -/
theorem top_fin_two_cycleWeight_bridge_counterexample :
    let G := (⊤ : SimpleGraph (Fin 2))
    (univ : Finset (Fin 2)) ∈ G.cliqueFinset 2 ∧ cliqueMaxCycleLength G univ = 0 ∧
      (cliqueMaxCycleLength G univ).choose 2 = 0 ∧
      ∑ T ∈ G.cliqueFinset 2, cycleOrderWeight G 2 T = 0 ∧
      ∑ T ∈ G.cliqueFinset 2, cycleSizeWeight G 2 T = 0 ∧
      (0 : ℝ) < (Fintype.card (Fin 2) : ℝ) - 1 ∧ (0 : ℝ) < (#G.edgeFinset : ℝ) ∧
      G.IsBlock Set.univ ∧ ∀ B : Set (Fin 2), G.IsBlock B → G.IsClique B ∧ 2 ≤ B.ncard := by
  dsimp only; have hcl2 : (⊤ : SimpleGraph (Fin 2)).cliqueFinset 2 = {univ} := by decide
  have hempty : {k | 3 ≤ k ∧ ∃ S : (⊤ : SimpleGraph (Fin 2)).Subgraph,
      Nonempty (cycleGraph k ≃g S.coe) ∧ ((univ : Finset (Fin 2)) : Set (Fin 2)) ⊆ S.verts} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k ⟨hk, S, ⟨e⟩, _⟩ ↦
      absurd (Fintype.card_le_of_injective (S.coeCopy.comp e.toCopy)
        (S.coeCopy.comp e.toCopy).injective) (by simp; omega)
  have hlen : cliqueMaxCycleLength (⊤ : SimpleGraph (Fin 2)) univ = 0 := by
    rw [cliqueMaxCycleLength_def, hempty, csSup_empty]; rfl
  have hcov := isClique_connected_and_not_isCutVertex (G := (⊤ : SimpleGraph (Fin 2)))
    (B := Set.univ) ⟨0, trivial⟩ (fun _ _ _ _ h ↦ h)
  have hblk : (⊤ : SimpleGraph (Fin 2)).IsBlock Set.univ := SimpleGraph.isBlock_iff.mpr ⟨hcov.1,
    hcov.2, fun _ _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
  refine ⟨by rw [hcl2]; simp, hlen, by rw [hlen]; decide,
    by rw [hcl2, sum_singleton, cycleOrderWeight_def, hlen, cycleOrderAuxWeight_def]; norm_num,
    by rw [hcl2, sum_singleton, cycleSizeWeight_def, hlen, cycleSizeAuxWeight_def]; norm_num,
    by norm_num, by rw [show #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 by decide]; norm_num,
    hblk, fun B hB ↦ ?_⟩
  rw [hB.eq_of_subset hcov.1 hcov.2 (Set.subset_univ B)]
  exact ⟨fun _ _ _ _ h ↦ h, by rw [Set.ncard_univ, Nat.card_fin]⟩
/-- Disconnected counterexample on $K_3 \sqcup K_3$ (`cliqueUnion (fun _ : Fin 2 ↦ 3)`, `n = 6`,
`t = 3`): every block is a `3`-clique, yet `∑ cycleOrderWeight = 4 < 5 = n - 1`. -/
theorem cliqueUnion_two_three_cycleOrderWeight_disconnected_counterexample :
    let G := cliqueUnion (fun _ : Fin 2 ↦ 3)
    Fintype.card (Σ _ : Fin 2, Fin 3) = 6 ∧ ¬ G.Connected ∧
      (∀ B : Set (Σ _ : Fin 2, Fin 3), G.IsBlock B → G.IsClique B ∧ B.ncard = 3) ∧
      ∑ T ∈ G.cliqueFinset 3, cycleOrderWeight G 3 T = 4 ∧
      ∑ T ∈ G.cliqueFinset 3, cycleSizeWeight G 3 T = (#G.edgeFinset : ℝ) := by
  let G := cliqueUnion (fun _ : Fin 2 ↦ 3)
  obtain ⟨hreach, hblocks, hlen⟩ := fiberClique_blocks_and_cycleLength (G := G) Sigma.fst
    (fun _ _ ↦ cliqueUnion_adj) (by decide)
  refine ⟨by decide, fun hc ↦ absurd (hreach (hc.preconnected ⟨0, 0⟩ ⟨1, 0⟩)) (by decide),
    hblocks, ?_, ?_⟩
  · rw [sum_congr rfl fun T hT ↦ by rw [cycleOrderWeight_def, hlen T hT, cycleOrderAuxWeight_def],
      sum_const, show #(G.cliqueFinset 3) = 2 by decide, nsmul_eq_mul]; norm_num
  · rw [sum_congr rfl fun T hT ↦ by rw [cycleSizeWeight_def, hlen T hT, cycleSizeAuxWeight_def],
      sum_const, show #(G.cliqueFinset 3) = 2 by decide, show #G.edgeFinset = 6 by decide,
      nsmul_eq_mul]; norm_num
/-- The `5`-vertex bowtie cactus graph on `Fin 5`: triangles `{0, 1, 2}` and `{0, 3, 4}`. -/
@[expose] def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (({u, v} : Finset (Fin 5)) ⊆ {0, 1, 2} ∨
    ({u, v} : Finset (Fin 5)) ⊆ {0, 3, 4})
  symm.symm _ _ h := ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl
/-- Decidable adjacency instance for `bowtieGraph`. -/
local instance instDecidableRelBowtieGraphAdj : DecidableRel bowtieGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (({u, v} : Finset (Fin 5)) ⊆ {0, 1, 2} ∨
    ({u, v} : Finset (Fin 5)) ⊆ {0, 3, 4})))
/-- Bowtie cactus equality witness (`t = 3`): connected non-complete graph with blocks `{0, 1, 2}`
and `{0, 3, 4}`, `∑ cycleOrderWeight = 4 = 5 - 1`, and `∑ cycleSizeWeight = 6 = #edgeFinset`. -/
theorem bowtieGraph_cycleWeight_eq :
    bowtieGraph.Connected ∧ bowtieGraph ≠ ⊤ ∧
      (∀ B : Set (Fin 5), bowtieGraph.IsBlock B ↔
        B = ({0, 1, 2} : Set (Fin 5)) ∨ B = ({0, 3, 4} : Set (Fin 5))) ∧
      ∑ T ∈ bowtieGraph.cliqueFinset 3, cycleOrderWeight bowtieGraph 3 T =
        (Fintype.card (Fin 5) : ℝ) - 1 ∧
      ∑ T ∈ bowtieGraph.cliqueFinset 3, cycleSizeWeight bowtieGraph 3 T =
        (#bowtieGraph.edgeFinset : ℝ) := by
  let B₁ : Set (Fin 5) := {0, 1, 2}; let B₂ : Set (Fin 5) := {0, 3, 4}
  let T₁ : Finset (Fin 5) := {0, 1, 2}; let T₂ : Finset (Fin 5) := {0, 3, 4}
  have hB₁ : B₁ = (T₁ : Set (Fin 5)) := by ext x; simp [B₁, T₁]
  have hB₂ : B₂ = (T₂ : Set (Fin 5)) := by ext x; simp [B₂, T₂]
  have hconn : bowtieGraph.Connected := Connected.mk fun u v ↦ by
    have hr0 (w : Fin 5) : bowtieGraph.Reachable 0 w := by
      fin_cases w <;> first | exact .rfl | exact Adj.reachable (by decide)
    exact (hr0 u).symm.trans (hr0 v)
  have hne_top : bowtieGraph ≠ ⊤ := fun h ↦
    absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 3)) (by decide)
  have hwalk_trap {a b : Fin 5} (p : bowtieGraph.Walk a b) :
      (a = 1 ∨ a = 2) → (∀ y ∈ p.support, y ≠ 0) → (b = 1 ∨ b = 2) := by
    induction p with
    | nil => intro ha _; exact ha
    | @cons u w _ hadj q ih =>
      intro hu hno0; have hw0 : w ≠ 0 := hno0 w (List.mem_cons_of_mem u q.start_mem_support)
      exact ih (by clear hno0 q ih; revert hadj hu hw0; fin_cases u <;> fin_cases w <;> decide)
        fun y hy ↦ hno0 y (List.mem_cons_of_mem u hy)
  have hcov1 := isClique_connected_and_not_isCutVertex (G := bowtieGraph) (B := B₁)
    ⟨0, by simp [B₁]⟩ (hB₁ ▸ show ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → bowtieGraph.Adj u v by decide)
  have hcov2 := isClique_connected_and_not_isCutVertex (G := bowtieGraph) (B := B₂)
    ⟨0, by simp [B₂]⟩ (hB₂ ▸ show ∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → bowtieGraph.Adj u v by decide)
  have hsub_or {C : Set (Fin 5)} (hCconn : (bowtieGraph.induce C).Connected)
      (hCcut : ∀ v, ¬(bowtieGraph.induce C).IsCutVertex v) : C ⊆ B₁ ∨ C ⊆ B₂ := by
    by_contra! hnot; obtain ⟨a, haC, ha1⟩ := Set.not_subset.mp hnot.1
    obtain ⟨b, hbC, hb2⟩ := Set.not_subset.mp hnot.2
    have ha34 : a = 3 ∨ a = 4 := by revert ha1; fin_cases a <;> decide
    have hb12 : b = 1 ∨ b = 2 := by revert hb2; fin_cases b <;> decide
    have ha12 : a = 1 ∨ a = 2 := by
      by_cases h0C : (0 : Fin 5) ∈ C
      · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne (x := 0)
          hCconn hCcut hbC haC (by rcases hb12 with rfl | rfl <;> decide)
          (by rcases ha34 with rfl | rfl <;> decide)
        exact hwalk_trap p hb12 fun y hy ↦ (hp y hy).2
      · obtain ⟨q⟩ := hCconn.preconnected ⟨b, hbC⟩ ⟨a, haC⟩
        have hsup : ∀ y ∈ (q.map (Embedding.induce C).toHom).support, y ≠ 0 := by
          rw [Walk.support_map]; rintro y hy rfl
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hy; exact h0C (hz ▸ z.2)
        exact hwalk_trap (q.map (Embedding.induce C).toHom) hb12 hsup
    rcases ha34 with rfl | rfl <;> rcases ha12 with h | h <;> exact absurd h (by decide)
  have hB₁_blk : bowtieGraph.IsBlock B₁ := SimpleGraph.isBlock_iff.mpr ⟨hcov1.1, hcov1.2,
    fun C hCc hCcut hsub ↦ le_antisymm hsub <| (hsub_or hCc hCcut).resolve_right fun hC2 ↦
      absurd (hC2 (hsub (show (1 : Fin 5) ∈ B₁ by simp [B₁]))) (by decide)⟩
  have hB₂_blk : bowtieGraph.IsBlock B₂ := SimpleGraph.isBlock_iff.mpr ⟨hcov2.1, hcov2.2,
    fun C hCc hCcut hsub ↦ le_antisymm hsub <| (hsub_or hCc hCcut).resolve_left fun hC1 ↦
      absurd (hC1 (hsub (show (3 : Fin 5) ∈ B₂ by simp [B₂]))) (by decide)⟩
  have hblk_iff (B : Set (Fin 5)) : bowtieGraph.IsBlock B ↔ B = B₁ ∨ B = B₂ :=
    ⟨fun hB ↦ (hsub_or hB.connected hB.not_isCutVertex).imp
        (hB.eq_of_subset hcov1.1 hcov1.2) (hB.eq_of_subset hcov2.1 hcov2.2),
      fun h ↦ h.elim (· ▸ hB₁_blk) (· ▸ hB₂_blk)⟩
  have hblk_le3 (B : Set (Fin 5)) (hB : bowtieGraph.IsBlock B) : B.ncard ≤ 3 :=
    ((hblk_iff B).mp hB).elim (fun h ↦ h ▸ by rw [hB₁, Set.ncard_coe_finset]; decide)
      (fun h ↦ h ▸ by rw [hB₂, Set.ncard_coe_finset]; decide)
  have hlen (T : Finset (Fin 5)) (hT : T ∈ bowtieGraph.cliqueFinset 3) :
      cliqueMaxCycleLength bowtieGraph T = 3 := le_antisymm
    (cliqueMaxCycleLength_le_of_isBlock_ncard_le hblk_le3 T)
    (le_cliqueMaxCycleLength_of_isNClique le_rfl (mem_cliqueFinset_iff.mp hT))
  refine ⟨hconn, hne_top, hblk_iff, ?_, ?_⟩
  · rw [sum_congr rfl fun T hT ↦ by rw [cycleOrderWeight_def, hlen T hT, cycleOrderAuxWeight_def],
      sum_const, show #(bowtieGraph.cliqueFinset 3) = 2 by decide, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  · rw [sum_congr rfl fun T hT ↦ by rw [cycleSizeWeight_def, hlen T hT, cycleSizeAuxWeight_def],
      sum_const, show #(bowtieGraph.cliqueFinset 3) = 2 by decide,
      show #bowtieGraph.edgeFinset = 6 by decide, nsmul_eq_mul]; norm_num
/-! ### 4. Cycle-Bound Predicates and Hypergraph Edge Problem (Conjecture 6.5) -/
/-- Upper-bound predicate for localized cycle-order clique sums (`3 ≤ t`). -/
def LocalizedCycleOrderBound (t : ℕ) : Prop :=
  3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T ≤ (n : ℝ) - 1
/-- Equivalence form of `LocalizedCycleOrderBound`. -/
@[simp] theorem localizedCycleOrderBound_iff {t : ℕ} :
    LocalizedCycleOrderBound t ↔
      (3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T ≤ (n : ℝ) - 1) := by rfl
/-- Literal equality predicate for localized cycle-order sums (`3 ≤ t`, `1 ≤ n`, omitting
`G.Connected` and singleton blocks). -/
def LocalizedCycleOrderLiteralEq (t : ℕ) : Prop :=
  3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T = (n : ℝ) - 1 ↔
      ∀ B : Set (Fin n), G.IsBlock B → G.IsClique B ∧ t ≤ B.ncard)
/-- Equivalence form of `LocalizedCycleOrderLiteralEq`. -/
@[simp] theorem localizedCycleOrderLiteralEq_iff {t : ℕ} :
    LocalizedCycleOrderLiteralEq t ↔
      (3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T = (n : ℝ) - 1 ↔
          ∀ B : Set (Fin n), G.IsBlock B → G.IsClique B ∧ t ≤ B.ncard)) := by rfl
/-- Connected-repaired equality predicate for localized cycle-order sums (`3 ≤ t`). -/
def LocalizedCycleOrderConnectedEq (t : ℕ) : Prop :=
  3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T = (n : ℝ) - 1 ↔
      G.Connected ∧ ∀ B : Set (Fin n), G.IsBlock B → B.ncard = 1 ∨ (G.IsClique B ∧ t ≤ B.ncard))
/-- Equivalence form of `LocalizedCycleOrderConnectedEq`. -/
@[simp] theorem localizedCycleOrderConnectedEq_iff {t : ℕ} :
    LocalizedCycleOrderConnectedEq t ↔
      (3 ≤ t → ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∑ T ∈ G.cliqueFinset t, cycleOrderWeight G t T = (n : ℝ) - 1 ↔
          G.Connected ∧
            ∀ B : Set (Fin n), G.IsBlock B → B.ncard = 1 ∨ (G.IsClique B ∧ t ≤ B.ncard))) := by rfl
/-- Upper-bound predicate for localized cycle-size clique sums (`3 ≤ t`). -/
def LocalizedCycleSizeBound (t : ℕ) : Prop :=
  3 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ∑ T ∈ G.cliqueFinset t, cycleSizeWeight G t T ≤ (#G.edgeFinset : ℝ)
/-- Equivalence form of `LocalizedCycleSizeBound`. -/
@[simp] theorem localizedCycleSizeBound_iff {t : ℕ} :
    LocalizedCycleSizeBound t ↔
      (3 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ∑ T ∈ G.cliqueFinset t, cycleSizeWeight G t T ≤ (#G.edgeFinset : ℝ)) := by rfl
/-- Equality characterization predicate for localized cycle-size sums (`3 ≤ t`). -/
def LocalizedCycleSizeEq (t : ℕ) : Prop :=
  3 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∑ T ∈ G.cliqueFinset t, cycleSizeWeight G t T = (#G.edgeFinset : ℝ) ↔
      ∀ B : Set (Fin n), G.IsBlock B → B.ncard = 1 ∨ (G.IsClique B ∧ t ≤ B.ncard))
/-- Equivalence form of `LocalizedCycleSizeEq`. -/
@[simp] theorem localizedCycleSizeEq_iff {t : ℕ} :
    LocalizedCycleSizeEq t ↔
      (3 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∑ T ∈ G.cliqueFinset t, cycleSizeWeight G t T = (#G.edgeFinset : ℝ) ↔
          ∀ B : Set (Fin n), G.IsBlock B → B.ncard = 1 ∨ (G.IsClique B ∧ t ≤ B.ncard))) := by rfl
private def twoTrianglesFin6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.1 / 3 = v.1 / 3
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl
private local instance instDecidableRelTwoTrianglesFin6 : DecidableRel twoTrianglesFin6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1 / 3 = v.1 / 3))
/-- Disproof of `LocalizedCycleOrderLiteralEq 3` via disconnected $K_3 \sqcup K_3$ on `Fin 6`. -/
theorem not_localizedCycleOrderLiteralEq_three : ¬ LocalizedCycleOrderLiteralEq 3 := by
  intro h; obtain ⟨_, hblocks, hlen⟩ := fiberClique_blocks_and_cycleLength (G := twoTrianglesFin6)
    (fun u : Fin 6 ↦ u.1 / 3) (fun _ _ ↦ Iff.rfl) (by decide)
  have hlhs := (h (le_refl 3) 6 (by omega) twoTrianglesFin6).mpr
    fun B hB ↦ ⟨(hblocks B hB).1, (hblocks B hB).2.ge⟩
  rw [sum_congr rfl fun T hT ↦ by rw [cycleOrderWeight_def, hlen T hT, cycleOrderAuxWeight_def],
    sum_const, show #(twoTrianglesFin6.cliqueFinset 3) = 2 by decide, nsmul_eq_mul] at hlhs
  norm_num at hlhs
/-- Singleton-block counterexample on `K₁` (`n = 1`, `t = 3`): `∑ cycleOrderWeight = 0 = 1 - 1`,
yet `{0}` is a block of `K₁` with `ncard = 1 < 3`. -/
theorem top_fin_one_cycleOrder_literalEq_counterexample :
    let G := (⊤ : SimpleGraph (Fin 1))
    ∑ T ∈ G.cliqueFinset 3, cycleOrderWeight G 3 T = (Fintype.card (Fin 1) : ℝ) - 1 ∧
      G.IsBlock ({(0 : Fin 1)} : Set (Fin 1)) ∧ ({(0 : Fin 1)} : Set (Fin 1)).ncard = 1 := by
  dsimp only
  refine ⟨?_, (SimpleGraph.isBlock_singleton_iff_isIsolated _ _).mpr
      (SimpleGraph.IsIsolated.of_subsingleton _ _), Set.ncard_singleton 0⟩
  rw [show (⊤ : SimpleGraph (Fin 1)).cliqueFinset 3 = ∅ by decide, sum_empty, Fintype.card_fin]
  norm_num
/-- Well-definedness predicate asserting every `t`-clique (`2 ≤ t`) lies in a cycle
of length at least `3`. -/
def CycleCliqueWellDefined (t : ℕ) : Prop :=
  2 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
    G.IsNClique t T → ∃ k, 3 ≤ k ∧ ∃ S : G.Subgraph,
      Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set (Fin n)) ⊆ S.verts
/-- Equivalence form of `CycleCliqueWellDefined`. -/
theorem cycleCliqueWellDefined_iff {t : ℕ} :
    CycleCliqueWellDefined t ↔
      (2 ≤ t → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
        G.IsNClique t T → ∃ k, 3 ≤ k ∧ ∃ S : G.Subgraph,
          Nonempty (cycleGraph k ≃g S.coe) ∧ (T : Set (Fin n)) ⊆ S.verts) := by rfl
/-- Every `t`-clique with `3 ≤ t` lies in a `t`-cycle subgraph. -/
theorem cycleCliqueWellDefined_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    CycleCliqueWellDefined t := by
  intro _ n G T hT
  let eT : Fin t ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT.card_eq])).symm
  let f : Copy (cycleGraph t) G :=
    ⟨⟨fun i ↦ (eT i).1, fun hij ↦
        hT.isClique (eT _).2 (eT _).2 (Subtype.coe_ne_coe.mpr (eT.injective.ne hij.ne))⟩,
      fun _ _ hEq ↦ eT.injective (Subtype.ext hEq)⟩
  refine ⟨t, ht, f.toSubgraph, ⟨f.isoToSubgraph⟩, fun x hx ↦ ⟨eT.symm ⟨x, hx⟩, trivial, ?_⟩⟩
  change (eT (eT.symm ⟨x, hx⟩)).1 = x; rw [eT.apply_symm_apply]
/-- Disproof of `CycleCliqueWellDefined 2` via `K₂` (`univ` lies in no cycle of length `≥ 3`). -/
theorem not_cycleCliqueWellDefined_two : ¬ CycleCliqueWellDefined 2 := by
  intro h
  have hcl : (⊤ : SimpleGraph (Fin 2)).IsNClique 2 (univ : Finset (Fin 2)) := by
    rw [isNClique_iff]; exact ⟨fun _ _ _ _ hne ↦ hne, by simp⟩
  obtain ⟨k, hk, S, ⟨e⟩, _⟩ := h le_rfl 2 (⊤ : SimpleGraph (Fin 2)) univ hcl
  exact absurd (Fintype.card_le_of_injective (S.coeCopy.comp e.toCopy)
    (S.coeCopy.comp e.toCopy).injective) (by simp; omega)
/-- Localized hypergraph edge weight $s'(T) = 1 / \binom{x(T) - q}{t - q}$. -/
noncomputable def hypergraphEdgeStarWeight {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) : ℝ :=
  hypergraphStarAuxWeight t q (hypergraphCliqueParam H i hq T)
/-- Definitional unfolding of `hypergraphEdgeStarWeight`. -/
theorem hypergraphEdgeStarWeight_def {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) :
    hypergraphEdgeStarWeight H i hq t T =
      hypergraphStarAuxWeight t q (hypergraphCliqueParam H i hq T) := by rfl
/-- Explicit reciprocal form of `hypergraphEdgeStarWeight`. -/
theorem hypergraphEdgeStarWeight_eq_div {q : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph q V) (i : ℕ) (hq : i < q) (t : ℕ) (T : Finset V) :
    hypergraphEdgeStarWeight H i hq t T =
      1 / genChoose (hypergraphCliqueParam H i hq T - (q : ℝ)) (t - q) := by
  rw [hypergraphEdgeStarWeight_def, hypergraphStarAuxWeight_def]
/-- Positivity of `hypergraphEdgeStarWeight` on `T ∈ H.cliqueFinset t` (`i < q ≤ t`). -/
theorem hypergraphEdgeStarWeight_pos_of_mem_cliqueFinset {q t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : TauCeti.UniformHypergraph q V} {i : ℕ} (hq : i < q) (hqt : q ≤ t)
    {T : Finset V} (hT : T ∈ H.cliqueFinset t) :
    0 < genChoose (hypergraphCliqueParam H i hq T - (q : ℝ)) (t - q) ∧
      0 < hypergraphEdgeStarWeight H i hq t T := by
  simpa [hypergraphEdgeStarWeight_def] using
    hypergraphStarAuxWeight_pos (x := hypergraphCliqueParam H i hq T) (i := q) hqt
      (by linarith [le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT])
/-- Strict antitonicity of `x ↦ 1 / genChoose (x - q) (t - q)` on `[t, ∞)` for `q < t`. -/
theorem strictAntiOn_hypergraphEdgeStarWeight_aux {t q : ℕ} (hqt : q < t) :
    StrictAntiOn (hypergraphStarAuxWeight t q) (Set.Ici (t : ℝ)) :=
  strictAntiOn_hypergraphStarAuxWeight hqt
/-- Predicate for the localized hypergraph edge bound on `t`-clique sums (`1 ≤ i < q ≤ t`). -/
def LocalizedHypergraphEdgeBound (t q i : ℕ) : Prop :=
  1 ≤ i → ∀ (hq : i < q), q ≤ t → ∀ (n : ℕ) (H : TauCeti.UniformHypergraph q (Fin n)),
    ∑ T ∈ H.cliqueFinset t, hypergraphEdgeStarWeight H i hq t T ≤
      (#H.edges : ℝ) / (t.choose q : ℝ)
/-- Equivalence form of `LocalizedHypergraphEdgeBound`. -/
@[simp] theorem localizedHypergraphEdgeBound_iff {t q i : ℕ} :
    LocalizedHypergraphEdgeBound t q i ↔
      (1 ≤ i → ∀ (hq : i < q), q ≤ t → ∀ (n : ℕ) (H : TauCeti.UniformHypergraph q (Fin n)),
        ∑ T ∈ H.cliqueFinset t, hypergraphEdgeStarWeight H i hq t T ≤
          (#H.edges : ℝ) / (t.choose q : ℝ)) := by rfl
/-- Unconditional base case `LocalizedHypergraphEdgeBound q q i` at `t = q` (`1 ≤ i < q`). -/
theorem localizedHypergraphEdgeBound_self (q i : ℕ) : LocalizedHypergraphEdgeBound q q i := by
  intro _ hq _ n H
  have hw (T : Finset (Fin n)) (hT : T ∈ H.cliqueFinset q) :
      hypergraphEdgeStarWeight H i hq q T = 1 := by
    have hle := le_hypergraphCliqueParam_of_mem_cliqueFinset hq le_rfl hT
    rw [hypergraphEdgeStarWeight_eq_div, Nat.sub_self,
      genChoose_zero_right_of_neg_one_le (by linarith), div_one]
  rw [sum_congr rfl hw, sum_const, H.cliqueFinset_self, Nat.choose_self, Nat.cast_one, div_one,
    nsmul_eq_mul, mul_one]
/-- Complete `q`-uniform hypergraphs `complete q (Fin n)` (`i < q ≤ t ≤ n`) attain equality. -/
theorem sum_hypergraphEdgeStarWeight_complete {i q t n : ℕ} (hq : i < q) (hqt : q ≤ t)
    (htn : t ≤ n) :
    ∑ T ∈ (TauCeti.UniformHypergraph.complete q (Fin n)).cliqueFinset t,
        hypergraphEdgeStarWeight (TauCeti.UniformHypergraph.complete q (Fin n)) i hq t T =
      (#(TauCeti.UniformHypergraph.complete q (Fin n)).edges : ℝ) / (t.choose q : ℝ) := by
  let H := TauCeti.UniformHypergraph.complete q (Fin n)
  have hxI {I : Finset (Fin n)} (hI : #I = i) : subsetDegreeParam H i hq I = (n : ℝ) :=
    (subsetDegreeParam_unique
      (by linarith [show (q : ℝ) ≤ n by exact_mod_cast hqt.trans htn]) <| by
      rw [show H.codegree I = (n - i).choose (q - i) by
            simpa [H] using TauCeti.UniformHypergraph.codegree_complete (V := Fin n) hq.le hI,
          ← Nat.cast_sub (hq.le.trans (hqt.trans htn)), genChoose_natCast]).symm
  have hwT (T : Finset (Fin n)) (hT : T ∈ H.cliqueFinset t) :
      hypergraphEdgeStarWeight H i hq t T = 1 / ((n - q).choose (t - q) : ℝ) := by
    have hTc : #T = t := (TauCeti.UniformHypergraph.mem_cliqueFinset_iff.mp hT).1
    obtain ⟨I₀, hI₀T, hI₀c⟩ := exists_subset_card_eq (by omega : i ≤ #T)
    have hI₀m : I₀ ∈ T.powersetCard i := mem_powersetCard.mpr ⟨hI₀T, hI₀c⟩
    have hxT : hypergraphCliqueParam H i hq T = (n : ℝ) := le_antisymm
      (by rw [hypergraphCliqueParam_of_nonempty H i hq ⟨I₀, hI₀m⟩]
          exact sup'_le _ _ fun I hI ↦ (hxI (mem_powersetCard.mp hI).2).le)
      ((hxI hI₀c).symm.trans_le (subsetDegreeParam_le_hypergraphCliqueParam H hq hI₀m))
    rw [hypergraphEdgeStarWeight_eq_div, hxT, ← Nat.cast_sub (hqt.trans htn), genChoose_natCast]
  rw [sum_congr rfl hwT, sum_const, nsmul_eq_mul,
    show #(H.cliqueFinset t) = n.choose t by simp [H],
    show #H.edges = n.choose q by simp [H, TauCeti.UniformHypergraph.card_edges_complete]]
  have habs := genChoose_mul_genChoose_sub (n : ℝ) hqt
  rw [← Nat.cast_sub (hqt.trans htn)] at habs; simp only [genChoose_natCast] at habs
  have hnq := Nat.cast_ne_zero (R := ℝ).mpr (Nat.choose_pos (Nat.sub_le_sub_right htn q)).ne'
  have htq := Nat.cast_ne_zero (R := ℝ).mpr (Nat.choose_pos hqt).ne'; field_simp; nlinarith [habs]
/-- `LocalizedHypergraphEdgeBound t q i` (`1 ≤ i < q ≤ t`) implies Kirsch–Radcliffe's
edge-clique bound. -/
theorem card_cliqueFinset_le_edges_of_localizedHypergraphEdgeBound {i q t n : ℕ}
    (hconj : LocalizedHypergraphEdgeBound t q i) (hi : 1 ≤ i) (hq : i < q) (hqt : q ≤ t)
    (H : TauCeti.UniformHypergraph q (Fin n)) {x : ℝ} (hx : (q : ℝ) ≤ x)
    (hdeg : (H.maxCodegree i : ℝ) ≤ genChoose (x - (i : ℝ)) (q - i)) :
    (#(H.cliqueFinset t) : ℝ) ≤ (#H.edges : ℝ) / genChoose x q * genChoose x t := by
  have hxT_le {T} (hT : T ∈ H.cliqueFinset t) : hypergraphCliqueParam H i hq T ≤ x :=
    hypergraphCliqueParam_le_of_maxCodegree_le H hq hqt (by linarith) hdeg hT
  by_cases hne : (H.cliqueFinset t).Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have htx := (le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT₀).trans (hxT_le hT₀)
    have hden_pos := (hypergraphStarAuxWeight_pos hqt (by linarith : (t : ℝ) - 1 < x)).1
    have hxq_ne : genChoose x q ≠ 0 := ((genChoose_pos_iff (hi.trans hq.le)).mpr
      (by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hi.trans hq.le])).ne'
    have htq_ne := (Nat.cast_pos (α := ℝ).mpr (Nat.choose_pos hqt)).ne'
    have hlow (T : Finset (Fin n)) (hT : T ∈ H.cliqueFinset t) :
        1 / genChoose (x - (q : ℝ)) (t - q) ≤ hypergraphEdgeStarWeight H i hq t T := by
      have htT := le_hypergraphCliqueParam_of_mem_cliqueFinset hq hqt hT
      rcases eq_or_lt_of_le hqt with rfl | hlt
      · rw [hypergraphEdgeStarWeight_eq_div, Nat.sub_self,
          genChoose_zero_right_of_neg_one_le (by linarith),
          genChoose_zero_right_of_neg_one_le (by linarith)]
      · rw [hypergraphEdgeStarWeight_def, ← hypergraphStarAuxWeight_def]
        exact (strictAntiOn_hypergraphStarAuxWeight hlt).antitoneOn
          (Set.mem_Ici.mpr htT) (Set.mem_Ici.mpr htx) (hxT_le hT)
    have hmul_le := (div_le_iff₀ hden_pos).mp <|
      (by rw [sum_const, nsmul_eq_mul, mul_one_div] :
        (#(H.cliqueFinset t) : ℝ) / genChoose (x - (q : ℝ)) (t - q) =
          ∑ _T ∈ H.cliqueFinset t, (1 / genChoose (x - (q : ℝ)) (t - q))).trans_le
        ((sum_le_sum hlow).trans (hconj hi hq hqt n H))
    exact hmul_le.trans_eq (by have h := genChoose_mul_genChoose_sub x hqt; field_simp; nlinarith)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (genChoose_nonneg x q))
      (genChoose_nonneg x t)
end Papers.arxiv_2301_05678
