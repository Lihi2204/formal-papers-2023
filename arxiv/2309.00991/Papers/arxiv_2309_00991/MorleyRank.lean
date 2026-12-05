module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
public import Papers.arxiv_2309_00991.SteinerInvariants
public import Papers.arxiv_2309_00991.TreeStability

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Morley Rank, SU-Rank, and Sharp Tuple Rank in $\mathcal{T}_\infty$ (`arXiv:2309.00991v1`, §3.2)

Formalization of Proposition 3.10, the counterexample to Lemma 3.12 and Theorem 3.13, the exact
sharp tuple rank
$\omega \cdot m + k_A$ (`exactTupleRank`), and the valid subcases in Section 3.2 of Darío García
& Melissa Robles, *"Pseudofiniteness and measurability of the everywhere infinite forest"*,
*J. Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under
standard Lean axioms.

## Main declarations

* `hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty`,
  `hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist`: exact tuple SU-rank and Morley rank
  $\omega \cdot m + k_A$ in $\kappa$-saturated models of $\mathcal{T}_\infty$
* `hasOrdMorleyRankIn_distAtom_T_infty`, `hasOrdMorleyRankIn_distAtom_T_infty_dist`,
  `hasOrdMorleyRankIn_top_T_infty`, `hasOrdMorleyRankIn_top_T_infty_dist`,
  `hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty`,
  `hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty_dist`:
  Proposition 3.10
* `hasOrdMorleyRankIn_distPair_eq_omega`, `ordMorleyRank_dist_one_pair_eq_omega`,
  `counterexample_lemma_3_12_and_thm_3_13`: counterexample to Lemma 3.12 and Theorem 3.13
* `lemma_3_12_of_c_mem_connClosure`, `lemma_3_12_of_mem_connClosure`,
  `thm_3_13_of_mem_connClosure`, `thm_3_13_of_distinct_nonConnComponents`: repaired subcases

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.2 (`L846–933`).

## Formalization notes

* **Lemma 3.12 (`\label{Lemma-RM-dist-1}`, `L886–914`) & Theorem 3.13 (`\label{MR-Tinfty}`,
  `L917–933`)**: `main.tex` L892 assumes without loss of generality that the closest vertex $e$
  lies on a path $P(b_1, a)$ with $a \in A$, overlooking vertices in components disjoint from
  $\mathrm{conn}(A)$. When $D(b/A) = \omega$ and $R(b, c)$, $\mathrm{RM}(b, c/A) = \omega$
  rather than $\omega + 1$ (`counterexample_lemma_3_12_and_thm_3_13`). The exact rank in
  saturated models is `exactTupleRank G A b` ($\omega \cdot m + k_A$), and Lemma 3.12 / Theorem
  3.13 hold under the repaired connectedness hypotheses below.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal Ordinal

/-! ## Section 1: Sharp Theorem 3.13 ($\mathrm{SU} = \mathrm{RM} = \omega \cdot m + k_A$) -/

private lemma connClosure_of_edist_lt_top {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hxy : G.edist x y < ⊤) (hy : y ∈ connClosure G A) : x ∈ connClosure G A :=
  let ⟨a, ha, hya⟩ := mem_connClosure_iff.mp hy
  mem_connClosure_iff.mpr
    ⟨a, ha, lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hxy, hya⟩)⟩

private lemma edist_eq_top_of_not_connClosure {V : Type*} {G : SimpleGraph V} {A : Set V}
    {x y : V} (hx : x ∉ connClosure G A) (hy : y ∈ connClosure G A) : G.edist x y = ⊤ :=
  eq_top_iff.mpr (not_lt.mp fun hlt ↦ hx (connClosure_of_edist_lt_top hlt hy))

private lemma mul_omega_add_nat_lt {m₁ k₁ m₂ : ℕ} (hm : m₁ < m₂) :
    ω * (m₁ : Ordinal.{0}) + (k₁ : Ordinal.{0}) < ω * (m₂ : Ordinal.{0}) := by
  have h1 : ω * (m₁ : Ordinal.{0}) + (k₁ : Ordinal.{0}) <
      ω * ((m₁ + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_add_one, mul_add_one]; exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
  exact h1.trans_le (mul_le_mul_right (Nat.cast_le.mpr hm) ω)

private lemma realizedForking_suRankGe {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    [Nonempty M] {α : Type*} (inv : Set M → (α → M) → Ordinal.{0})
    (hstep : ∀ A b, A.Finite → ∀ β < inv A b,
      ∃ (B : Set M) (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (u : Fin d → M),
        A ⊆ B ∧ B.Finite ∧ (∀ j, u j ∈ B) ∧ φ.Realize (Sum.elim b u) ∧
        φ.DividesOver M A u ∧ β ≤ inv B b) :
    ∀ (γ : Ordinal.{0}) (A : Set M) (b : α → M), A.Finite → γ ≤ inv A b →
      SURankGe M γ ((L[[A]].completeTheory M).typeOf b) := by
  intro γ; induction γ using WellFounded.induction (wellFounded_lt (α := Ordinal.{0})) with
  | h γ ih =>
    intro A b hA hle; rw [suRankGe_iff]; intro β hβ
    obtain ⟨B, d, φ, u, hAB, hBfin, huB, hreal, hdiv, hβ_le⟩ := hstep A b hA β (hβ.trans_le hle)
    let uB : Fin d → ↥B := fun j ↦ ⟨u j, huB j⟩
    let χ : L[[B]].Formula α :=
      BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ uB)))
    have hχ_real : ∀ a : α → M, χ.Realize a ↔ φ.Realize (Sum.elim a u) := fun a ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]; dsimp only [χ]
      rw [_root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
      exact Eq.to_iff (congrArg φ.Realize (by ext (_ | _) <;> rfl))
    refine ⟨B, hAB, (L[[B]].completeTheory M).typeOf b, isForkingTypeExtension_iff.mpr ⟨?_, ?_⟩,
      ih β hβ B b hBfin hβ_le⟩
    · intro ψ hψ; rw [Theory.CompleteType.formula_mem_typeOf] at hψ ⊢
      rwa [← Formula.realize_toAmbient, Formula.toAmbient_onFormula_inclusion hAB,
        Formula.realize_toAmbient]
    · refine ⟨χ, Theory.CompleteType.formula_mem_typeOf.mpr ((hχ_real b).mpr hreal), ?_⟩
      exact (hdiv.forksOver_instParam).of_imp fun a ha ↦ by
        rw [Formula.realize_instParam]; rw [Formula.realize_toAmbient, hχ_real] at ha; exact ha

private noncomputable def rayStep {V : Type*} {G : SimpleGraph V}
    (hinf : ∀ v, (G.neighborSet v).Infinite)
    (w : V) : ∀ k : ℕ, Σ v : V, {p : G.Walk w v // p.IsPath ∧ p.length = k}
  | 0 => ⟨w, .nil, Walk.IsPath.nil, rfl⟩
  | k + 1 =>
    let prev := rayStep hinf w k
    let S := ((hinf prev.1).sdiff prev.2.1.support.finite_toSet).nonempty
    let nxt := Classical.choose S
    have hn : nxt ∈ G.neighborSet prev.1 \ {x | x ∈ prev.2.1.support} :=
      Classical.choose_spec S
    have hadj : G.Adj prev.1 nxt := hn.1
    have hnot : nxt ∉ prev.2.1.support := hn.2
    ⟨nxt, prev.2.1.concat hadj, prev.2.2.1.concat hnot hadj,
      by rw [Walk.length_concat, prev.2.2.2]⟩

private lemma rayStep_succ {V : Type*} {G : SimpleGraph V}
    (hinf : ∀ v, (G.neighborSet v).Infinite) (w : V) (t : ℕ) :
    ∃ hadj : G.Adj (rayStep hinf w t).1 (rayStep hinf w (t + 1)).1,
      (rayStep hinf w (t + 1)).1 ∉ (rayStep hinf w t).2.1.support ∧
      (rayStep hinf w (t + 1)).2.1 = (rayStep hinf w t).2.1.concat hadj :=
  ⟨_, (Classical.choose_spec
    ((hinf (rayStep hinf w t).1).sdiff (rayStep hinf w t).2.1.support.finite_toSet).nonempty).2,
    rfl⟩

private lemma exists_ray_of_T_infty {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hinf : ∀ v, (G.neighborSet v).Infinite) (w : V) :
    ∃ ray : ℕ → V, ray 0 = w ∧ ∀ s t : ℕ, s ≤ t → G.edist (ray s) (ray t) = (t - s : ℕ) := by
  let ray : ℕ → V := fun k ↦ (rayStep hinf w k).1
  have hwalk : ∀ s t : ℕ, s ≤ t → ∃ q : G.Walk (ray s) (ray t),
      q.IsPath ∧ q.length = t - s ∧ ∀ x ∈ q.support, x ∈ (rayStep hinf w t).2.1.support := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base =>
      refine ⟨.nil, Walk.IsPath.nil, by simp, fun x hx ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ (rayStep hinf w s).2.1.end_mem_support
    | @succ t hst ih =>
      obtain ⟨q, hqp, hqlen, hqsub⟩ := ih
      obtain ⟨hadj, hnot, hpath⟩ := rayStep_succ hinf w t
      refine ⟨q.concat hadj, hqp.concat (fun hm ↦ hnot (hqsub _ hm)) hadj,
        by rw [Walk.length_concat, hqlen]; omega, fun x hx ↦ ?_⟩
      rw [hpath, Walk.support_concat, List.mem_append]
      rw [Walk.support_concat, List.mem_append] at hx
      exact hx.elim (fun hxq ↦ Or.inl (hqsub x hxq)) Or.inr
  refine ⟨ray, rfl, fun s t hst ↦ ?_⟩
  obtain ⟨q, hqp, hqlen, _⟩ := hwalk s t hst
  obtain ⟨q', hq'p, hq'len⟩ := q.reachable.exists_path_of_dist
  have hqq' : q = q' := congrArg Subtype.val ((hG.subsingleton_path _ _).elim ⟨q, hqp⟩ ⟨q', hq'p⟩)
  rw [← q.reachable.coe_dist_eq_edist, ← hq'len, ← hqq', hqlen]

private lemma exists_divides_step_exactTupleRank {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) {n : ℕ} (A : Set V) (hA : A.Finite)
    (b : Fin n → V) {β : Ordinal.{0}} (hβ : β < exactTupleRank G A b) :
    ∃ (B : Set V) (d : ℕ) (φ : Language.graph.Formula (Fin n ⊕ Fin d)) (u : Fin d → V),
      A ⊆ B ∧ B.Finite ∧ (∀ j, u j ∈ B) ∧ φ.Realize (Sum.elim b u) ∧
      φ.DividesOver V A u ∧ β ≤ exactTupleRank G B b := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  rw [exactTupleRank_def] at hβ
  set m := nonConnComponentCount G A b; set k := connSteinerRank G A b
  by_cases hk : 0 < k
  · have hex_i₀ : ∃ i₀ : Fin n, b i₀ ∈ connClosure G A ∧ b i₀ ∉ convClosure G A := by
      by_contra hnone; push Not at hnone
      have hsub : Set.range b ∩ connClosure G A ⊆ convClosure G A := by
        rintro x ⟨⟨i, rfl⟩, hconn⟩; exact hnone i hconn
      have hempty : convClosure G (A ∪ (Set.range b ∩ connClosure G A)) \ convClosure G A = ∅ :=
        Set.sdiff_eq_empty.mpr
          ((convClosure_mono (Set.union_subset (subset_convClosure G A) hsub)).trans
            (convClosure_idem hG A).le)
      exact hk.ne' (by
        rw [show k = connSteinerRank G A b from rfl, connSteinerRank_def, hempty]
        exact Set.ncard_empty _)
    obtain ⟨i₀, hi₀_conn, hi₀_not⟩ := hex_i₀
    obtain ⟨a₀, ha₀, hia₀⟩ := mem_connClosure_iff.mp hi₀_conn
    have hlt : G.edistToSet (b i₀) (convClosure G A) < ⊤ :=
      lt_of_le_of_lt (G.edistToSet_le_of_mem (subset_convClosure G A ha₀)) hia₀
    obtain ⟨c, ⟨hc, hc_min⟩, _⟩ :=
      existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG A) hlt
    have hcb_lt : G.edist c (b i₀) < ⊤ := by rwa [SimpleGraph.edist_comm, ← hc_min]
    have hed_coe : ∀ {u v : V}, G.edist u v < ⊤ → G.edist u v = (G.dist u v : ℕ∞) := fun h ↦
      (exists_walk_of_edist_ne_top h.ne).elim fun p _ ↦ p.reachable.coe_dist_eq_edist.symm
    have hcb_coe := hed_coe hcb_lt
    have hdist_pos : 1 ≤ G.dist c (b i₀) := Nat.pos_of_ne_zero fun h0 ↦ hi₀_not <| by
      rwa [← edist_eq_zero_iff.mp (hcb_coe.trans (by rw [h0]; rfl))]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, G.dist c (b i₀) = s + 1 := ⟨G.dist c (b i₀) - 1, by omega⟩
    have hcb_s : G.edist c (b i₀) = ((s + 1 : ℕ) : ℕ∞) := hcb_coe.trans (by rw [hs])
    obtain ⟨⟨w, ⟨hw_p, hcw⟩, _⟩, hwb⟩ :=
      existsUnique_mem_pathSet_edist hG hcb_s (by omega : 1 ≤ s + 1)
    have hwb_s : G.edist w (b i₀) = s := (hwb w hw_p hcw).trans (by simp)
    have hcw_adj : G.Adj c w := edist_eq_one_iff_adj.mp hcw
    have hw_not : w ∉ convClosure G A := fun hw_mem ↦ by
      have hinter := pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hc_min hlt
      rw [pathSet_comm] at hw_p
      have hwc := Set.mem_singleton_iff.mp (hinter.subset ⟨hw_p, hw_mem⟩)
      rw [hwc, SimpleGraph.edist_self] at hcw; exact absurd hcw (by simp)
    obtain ⟨a₁, ha₁, a₂, ha₂, hcp⟩ := mem_convClosure_iff.mp hc
    have hd₁₂_lt : G.edist a₁ a₂ < ⊤ := edist_lt_top_of_mem_pathSet hcp
    have hsplit := (pathSet_split_of_mem hG hcp).1
    let k₁ := G.dist a₁ c; let k₂ := G.dist c a₂
    have ha₁c : G.edist a₁ c = k₁ :=
      hed_coe (lt_of_le_of_lt le_self_add (hsplit.symm ▸ hd₁₂_lt))
    have hca₂ : G.edist c a₂ = k₂ :=
      hed_coe (lt_of_le_of_lt le_add_self (hsplit.symm ▸ hd₁₂_lt))
    have ha₁a₂ : G.edist a₁ a₂ = ((k₁ + k₂ : ℕ) : ℕ∞) := by
      rw [← hsplit, ha₁c, hca₂, Nat.cast_add]
    let φ : Language.graph.Formula (Fin n ⊕ Fin 3) :=
      graphDistFormula s (.inl i₀) (.inr 0) ⊓
      graphDistFormula (s + 1 + k₁) (.inl i₀) (.inr 1) ⊓
      graphDistFormula (s + 1 + k₂) (.inl i₀) (.inr 2)
    let B : Set V := insert w A; let u : Fin 3 → V := ![w, a₁, a₂]
    refine ⟨B, 3, φ, u, Set.subset_insert w A, hA.insert w, fun j ↦ by
      fin_cases j; exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ha₁,
        Set.mem_insert_of_mem _ ha₂], ?_, ?_, ?_⟩
    · have hinter_b := pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hc_min hlt
      have hadd_b := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc
        (hc_min ▸ hlt) hinter_b
      simp only [φ, u, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨⟨by rwa [SimpleGraph.edist_comm], ?_⟩, ?_⟩
      · rw [hadd_b a₁ (subset_convClosure G A ha₁), SimpleGraph.edist_comm, hcb_s,
          @SimpleGraph.edist_comm _ G c a₁, ha₁c, ← Nat.cast_add]
      · change G.edist (b i₀) a₂ = ↑(s + 1 + k₂)
        rw [hadd_b a₂ (subset_convClosure G A ha₂), SimpleGraph.edist_comm, hcb_s, hca₂,
          ← Nat.cast_add]
    · let emb := ((hinf c).sdiff (finite_convClosure hG hA)).natEmbedding
      let wt (t : ℕ) : V := (emb t).1
      have hwt_inj : Function.Injective wt := fun _ _ h ↦ emb.injective (Subtype.ext h)
      have hwt_adj : ∀ t, G.Adj c (wt t) := fun t ↦ (emb t).2.1
      have hwt_not : ∀ t, wt t ∉ convClosure G A := fun t ↦ (emb t).2.2
      have hadd_nbr : ∀ {v : V}, G.Adj c v → v ∉ convClosure G A →
          ∀ a ∈ convClosure G A, G.edist v a = 1 + G.edist c a := fun {v} hadjv hnv a ha ↦ by
        have hvc : G.edist v c = 1 := edist_eq_one_iff_adj.mpr hadjv.symm
        have hinter_v : pathSet G v c ∩ convClosure G A = {c} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨hzp, hzc⟩ ↦ ?_, by
            rintro rfl; exact ⟨right_mem_pathSet_of_edist_lt_top (hvc ▸ ENat.one_lt_top), hc⟩⟩
          have hsp := (pathSet_split_of_mem hG hzp).1; rw [hvc] at hsp
          have hcz : G.edist c z < ⊤ := by
            rw [SimpleGraph.edist_comm]
            exact lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.one_lt_top)
          have hvz : G.edist v z < ⊤ := lt_of_le_of_lt le_self_add (hsp.symm ▸ ENat.one_lt_top)
          rw [hed_coe hvz, @SimpleGraph.edist_comm _ G z c, hed_coe hcz, ← Nat.cast_add] at hsp
          have hsum : G.dist v z + G.dist c z = 1 := Nat.cast_injective hsp
          rcases Nat.eq_zero_or_pos (G.dist v z) with hvz0 | hvzpos
          · exact absurd
              (edist_eq_zero_iff.mp ((hed_coe hvz).trans (by rw [hvz0]; rfl)) ▸ hzc) hnv
          · exact (edist_eq_zero_iff.mp
              ((hed_coe hcz).trans (by exact_mod_cast (by omega)))).symm
        rw [edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc
          (hvc ▸ ENat.one_lt_top) hinter_v a ha, hvc]
      refine Formula.dividesOver_iff.mpr ⟨2, le_rfl, fun t ↦ ![wt t, a₁, a₂], fun t ↦ ?_, ?_⟩
      · have heq_w := fun a ha ↦
          (hadd_nbr (hwt_adj t) (hwt_not t) a ha).trans (hadd_nbr hcw_adj hw_not a ha).symm
        refine sameTupleTypeOver_of_edist_eq G rfl hM A (fun i j ↦ ?_) (fun i a ha ↦ ?_)
        · fin_cases i <;> fin_cases j <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
            Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, SimpleGraph.edist_self, u]
          · exact heq_w a₁ (subset_convClosure G A ha₁)
          · exact heq_w a₂ (subset_convClosure G A ha₂)
          · rw [@SimpleGraph.edist_comm _ G a₁ (wt t), @SimpleGraph.edist_comm _ G a₁ w]
            exact heq_w a₁ (subset_convClosure G A ha₁)
          · rw [@SimpleGraph.edist_comm _ G a₂ (wt t), @SimpleGraph.edist_comm _ G a₂ w]
            exact heq_w a₂ (subset_convClosure G A ha₂)
        · fin_cases i
          · exact heq_w a (subset_convClosure G A ha)
          · rfl
          · rfl
      · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨x, hx⟩
        obtain ⟨t₁, t₂, htne, rfl⟩ := Finset.card_eq_two.mp hJ
        have h1 := hx t₁ (Finset.mem_insert_self _ _)
        have h2 := hx t₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [φ, Formula.realize_inf, realize_graphDistFormula_iff_edist_eq,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
        have hxc : G.edist (x i₀) c = ((s + 1 : ℕ) : ℕ∞) := by
          obtain ⟨c', ⟨hc'p, hc'1, _, hc'iff⟩, _⟩ := exists_center_in_pathSet_of_bounds hG ha₁a₂
            (by omega : s + 1 + k₁ ≤ (s + 1 + k₂) + (k₁ + k₂))
            (by omega : s + 1 + k₂ ≤ (s + 1 + k₁) + (k₁ + k₂))
            (by omega : k₁ + k₂ ≤ (s + 1 + k₁) + (s + 1 + k₂)) ⟨s + 1, by omega⟩
          have hc'eq : c' = c :=
            (existsUnique_mem_pathSet_edist hG ha₁a₂ (by omega : k₁ ≤ k₁ + k₂)).1.unique
              ⟨hc'p, by rw [hc'1]; exact congrArg Nat.cast (by omega)⟩ ⟨hcp, ha₁c⟩
          rw [← hc'eq]
          exact ((hc'iff (x i₀)).mp ⟨h1.1.2, h1.2⟩).1.trans (congrArg Nat.cast (by omega))
        have hmem_wt : ∀ {t}, G.edist (x i₀) (wt t) = s → wt t ∈ pathSet G c (x i₀) :=
          fun {t} hxt ↦ (mem_pathSet_iff_edist_add_eq hG
            (by rw [SimpleGraph.edist_comm, hxc]; exact ENat.natCast_lt_top _)).mpr <| by
            rw [edist_eq_one_iff_adj.mpr (hwt_adj t), SimpleGraph.edist_comm, hxt,
              SimpleGraph.edist_comm, hxc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_comm 1 s]
        exact htne (hwt_inj (first_step_unique_in_pathSet_local hG (hwt_adj t₁) (hwt_adj t₂)
          (hmem_wt h1.1.1) (hmem_wt h2.1.1)))
    · have hw_conn : w ∈ connClosure G A :=
        connClosure_of_edist_lt_top (hwb_s ▸ ENat.natCast_lt_top s) hi₀_conn
      have hconn_eq : connClosure G B = connClosure G A := Subset.antisymm (fun v hv ↦ by
          obtain ⟨a, haB, hva⟩ := mem_connClosure_iff.mp hv
          rcases haB with rfl | haA
          · exact connClosure_of_edist_lt_top hva hw_conn
          · exact mem_connClosure_iff.mpr ⟨a, haA, hva⟩)
        fun v hv ↦ let ⟨a, ha, hva⟩ := mem_connClosure_iff.mp hv
          mem_connClosure_iff.mpr ⟨a, Set.mem_insert_of_mem w ha, hva⟩
      have hm_eq : nonConnComponentCount G B b = m := by
        let _ := Classical.propDecidable
        rw [show m = nonConnComponentCount G A b from rfl, nonConnComponentCount_def,
          nonConnComponentCount_def]
        dsimp only; congr 2; ext i; simp [hconn_eq]
      have hconvB : convClosure G B = insert w (convClosure G A) :=
        (Subset.antisymm (convClosure_mono (Set.insert_subset_insert (subset_convClosure G A)))
          ((convClosure_mono (Set.insert_subset (subset_convClosure G B (Set.mem_insert w A))
            (convClosure_mono (Set.subset_insert w A)))).trans (convClosure_idem hG B).le)).trans
          (convClosure_insert_neighbor hG (convClosure_idem hG A) hc hcw_adj hw_not)
      have hw_big : w ∈ convClosure G (A ∪ (Set.range b ∩ connClosure G A)) :=
        convClosure_idem hG _ ▸ mem_convClosure_iff.mpr ⟨c,
          convClosure_mono Set.subset_union_left hc, b i₀,
          subset_convClosure G _ (Or.inr ⟨⟨i₀, rfl⟩, hi₀_conn⟩), hw_p⟩
      have hbig_eq : convClosure G (B ∪ (Set.range b ∩ connClosure G B)) =
          convClosure G (A ∪ (Set.range b ∩ connClosure G A)) := by
        rw [hconn_eq]
        exact Subset.antisymm ((convClosure_mono (Set.union_subset
            (Set.insert_subset hw_big
              (Set.Subset.trans Set.subset_union_left (subset_convClosure G _)))
            (Set.Subset.trans Set.subset_union_right (subset_convClosure G _)))).trans
          (convClosure_idem hG _).le)
          (convClosure_mono (Set.union_subset_union_left _ (Set.subset_insert w A)))
      have hsplit := ncard_sdiff_split (convClosure_mono (Set.subset_insert w A))
        (convClosure_mono Set.subset_union_left)
        (finite_convClosure hG ((hA.insert w).union ((Set.finite_range b).inter_of_left _)))
        (X := convClosure G A) (Y := convClosure G B)
        (Z := convClosure G (B ∪ (Set.range b ∩ connClosure G B)))
      have hdiff_one : (insert w (convClosure G A) \ convClosure G A).ncard = 1 := by
        rw [show insert w (convClosure G A) \ convClosure G A = {w} from by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hw_not⟩⟩,
          Set.ncard_singleton]
      rw [hconvB, hbig_eq, hdiff_one] at hsplit
      have hk_eq : connSteinerRank G B b + 1 = k := by
        rw [connSteinerRank_def, hbig_eq, hconvB,
          show k = connSteinerRank G A b from rfl, connSteinerRank_def]; omega
      rw [exactTupleRank_def, hm_eq]
      have hsucc_eq : ω * (m : Ordinal.{0}) + (k : Ordinal.{0}) =
          (ω * (m : Ordinal.{0}) + (connSteinerRank G B b : Ordinal.{0})) + 1 := by
        rw [← hk_eq, Nat.cast_add_one, add_assoc]
      rw [hsucc_eq] at hβ; exact Order.lt_add_one_iff.mp hβ
  · have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero, add_zero] at hβ
    have hm_pos : 0 < m := by
      by_contra hm0; have hm_eq : m = 0 := by omega
      rw [hm_eq, Nat.cast_zero, mul_zero] at hβ; exact not_lt_bot hβ
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm', Nat.cast_add_one, mul_add_one] at hβ
    obtain ⟨r, hr1, hβ_le⟩ : ∃ r : ℕ, 1 ≤ r ∧ β ≤ ω * (m' : Ordinal.{0}) + (r : Ordinal.{0}) := by
      by_cases hlt_m : β < ω * (m' : Ordinal.{0})
      · exact ⟨1, le_rfl, hlt_m.le.trans le_self_add⟩
      · have hle_m : ω * (m' : Ordinal.{0}) ≤ β := not_lt.mp hlt_m
        have hsub_lt : β - ω * (m' : Ordinal.{0}) < ω := by
          rw [← add_lt_add_iff_left (ω * (m' : Ordinal.{0})), Ordinal.add_sub_cancel_of_le hle_m]
          exact hβ
        obtain ⟨n₀, hn₀⟩ := Ordinal.lt_omega0.mp hsub_lt
        exact ⟨n₀ + 1, by omega, by
          rw [← Ordinal.add_sub_cancel_of_le hle_m, hn₀]
          exact add_le_add_right (Nat.cast_le.mpr (by omega)) _⟩
    have hex_i₀ : ∃ i₀ : Fin n, b i₀ ∉ connClosure G A := by
      let _ := Classical.propDecidable
      let S₀ := Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A
      by_cases hne : S₀.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne; exact ⟨i₀, (Finset.mem_filter.mp hi₀).2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hm0 : m = 0 := by
          rw [show m = nonConnComponentCount G A b from rfl, nonConnComponentCount_def]
          dsimp only; change (S₀.image _).card = 0
          rw [hne, Finset.image_empty, Finset.card_empty]
        exact absurd hm0 hm_pos.ne'
    obtain ⟨i₀, hi₀_not⟩ := hex_i₀
    obtain ⟨w, hw⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf Set.finite_empty
      (b i₀) r
    have hbw : G.edist (b i₀) w = r := (mem_avoidBranchSphere_iff.mp hw).1
    have hw_not_conn : w ∉ connClosure G A := fun hw_c ↦
      hi₀_not (connClosure_of_edist_lt_top (hbw ▸ ENat.natCast_lt_top r) hw_c)
    obtain ⟨ray, hray0, hray_ed⟩ := exists_ray_of_T_infty hG hinf w
    let wt (t : ℕ) : V := ray ((2 * r + 1) * t)
    have hwt_not_conn : ∀ t, wt t ∉ connClosure G A := fun t hwt ↦
      hw_not_conn (connClosure_of_edist_lt_top
        (hray0 ▸ hray_ed 0 ((2 * r + 1) * t) (Nat.zero_le _) ▸ ENat.natCast_lt_top _) hwt)
    let φ : Language.graph.Formula (Fin n ⊕ Fin 1) := graphDistFormula r (.inl i₀) (.inr 0)
    refine ⟨insert w A, 1, φ, ![w], Set.subset_insert w A, hA.insert w,
      fun j ↦ by rw [Subsingleton.elim j 0]; exact Set.mem_insert _ _, ?_, ?_, ?_⟩
    · simp only [φ, realize_graphDistFormula_iff_edist_eq, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero]; exact hbw
    · refine Formula.dividesOver_iff.mpr ⟨2, le_rfl, fun t ↦ ![wt t], fun t ↦ ?_, ?_⟩
      · refine sameTupleTypeOver_of_edist_eq G rfl hM A (fun i j ↦ by
            rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [SimpleGraph.edist_self])
          fun i a ha ↦ by
            rw [Subsingleton.elim i 0]
            have ha_c : a ∈ connClosure G A := mem_connClosure_iff.mpr ⟨a, ha, by simp⟩
            exact (edist_eq_top_of_not_connClosure (hwt_not_conn t) ha_c).trans
              (edist_eq_top_of_not_connClosure hw_not_conn ha_c).symm
      · rw [Formula.isKInconsistentIn_iff]; intro J hJ ⟨x, hx⟩
        obtain ⟨t₁, t₂, htne, rfl⟩ := Finset.card_eq_two.mp hJ
        have h1 := hx t₁ (Finset.mem_insert_self _ _)
        have h2 := hx t₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [φ, realize_graphDistFormula_iff_edist_eq, Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero] at h1 h2
        have htri : G.edist (wt t₁) (wt t₂) ≤ (2 * r : ℕ) := by
          have htri' : G.edist (wt t₁) (wt t₂) ≤
              G.edist (wt t₁) (x i₀) + G.edist (x i₀) (wt t₂) := G.edist_triangle
          rwa [@SimpleGraph.edist_comm _ G (wt t₁) (x i₀), h1, h2, ← Nat.cast_add, ← two_mul]
            at htri'
        rcases lt_or_gt_of_ne htne with hlt | hlt
        · rw [hray_ed _ _ (Nat.mul_le_mul_left _ hlt.le), Nat.cast_le,
            ← Nat.mul_sub_left_distrib] at htri
          nlinarith [show 1 ≤ t₂ - t₁ by omega]
        · rw [@SimpleGraph.edist_comm _ G (wt t₁) (wt t₂),
            hray_ed _ _ (Nat.mul_le_mul_left _ hlt.le), Nat.cast_le,
            ← Nat.mul_sub_left_distrib] at htri
          nlinarith [show 1 ≤ t₁ - t₂ by omega]
    · have hm_new : nonConnComponentCount G (insert w A) b = m' := by
        let _ := Classical.propDecidable
        let cl (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ G.edist (b i) (b j) < ⊤
        let S₀ := Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A
        let S₁ := Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G (insert w A)
        have hi₀_mem : i₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_not⟩
        have hS₁_eq : S₁.image cl = (S₀.image cl).erase (cl i₀) := Finset.ext fun s ↦ by
          simp only [S₁, S₀, Finset.mem_image, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            refine ⟨fun heq ↦ hi ?_, i, fun hcon ↦ hi ?_, rfl⟩
            · have hj : i₀ ∈ cl i := heq ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simp [SimpleGraph.edist_self]⟩
              exact connClosure_of_edist_lt_top (Finset.mem_filter.mp hj).2
                (mem_connClosure_iff.mpr ⟨w, Set.mem_insert _ _, hbw ▸ ENat.natCast_lt_top r⟩)
            · obtain ⟨a, ha, hba⟩ := mem_connClosure_iff.mp hcon
              exact mem_connClosure_iff.mpr ⟨a, Set.mem_insert_of_mem w ha, hba⟩
          · rintro ⟨hne, i, hi, rfl⟩; refine ⟨i, fun hcon ↦ ?_, rfl⟩
            obtain ⟨a, ha, hba⟩ := mem_connClosure_iff.mp hcon
            rcases ha with rfl | haA
            · have hbi₀ : G.edist (b i) (b i₀) < ⊤ := lt_of_le_of_lt G.edist_triangle
                (ENat.add_lt_top.mpr ⟨hba, by
                  rw [SimpleGraph.edist_comm, hbw]; exact ENat.natCast_lt_top r⟩)
              refine hne (Finset.ext fun j ↦ ?_)
              simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hij ↦ lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
                  ⟨by rwa [SimpleGraph.edist_comm], hij⟩),
                fun hi₀j ↦ lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hbi₀, hi₀j⟩)⟩
            · exact hi (mem_connClosure_iff.mpr ⟨a, haA, hba⟩)
        rw [nonConnComponentCount_def]; dsimp only; change (S₁.image cl).card = m'
        rw [hS₁_eq, Finset.card_erase_of_mem (Finset.mem_image_of_mem cl hi₀_mem)]
        have hm_eq : (S₀.image cl).card = m' + 1 := by
          rw [← hm', show m = nonConnComponentCount G A b from rfl, nonConnComponentCount_def]
        exact Nat.succ_inj.mp ((Nat.sub_add_cancel
          (Finset.card_pos.mpr ⟨cl i₀, Finset.mem_image_of_mem cl hi₀_mem⟩)).trans hm_eq)
      have hconvB : convClosure G (insert w A) = insert w (convClosure G A) :=
        convClosure_insert_of_edist_eq_top hG fun a ha ↦
          edist_eq_top_of_not_connClosure hw_not_conn (mem_connClosure_iff.mpr ⟨a, ha, by simp⟩)
      have hwb_lt : G.edist w (b i₀) < ⊤ := by
        rw [SimpleGraph.edist_comm, hbw]; exact ENat.natCast_lt_top r
      have hsub_path : pathSet G w (b i₀) \ {w} ⊆
          convClosure G (insert w A ∪ (Set.range b ∩ connClosure G (insert w A))) \
            convClosure G (insert w A) := fun v ⟨hvp, hvw⟩ ↦ by
        refine ⟨mem_convClosure_iff.mpr ⟨w, Or.inl (Set.mem_insert w A), b i₀,
          Or.inr ⟨⟨i₀, rfl⟩, mem_connClosure_iff.mpr ⟨w, Set.mem_insert w A, hbw ▸
            ENat.natCast_lt_top r⟩⟩, hvp⟩, fun hvc ↦ ?_⟩
        rw [hconvB, Set.mem_insert_iff] at hvc; rcases hvc with rfl | hvcA
        · exact hvw rfl
        · obtain ⟨a₁, ha₁, _, _, hcp⟩ := mem_convClosure_iff.mp hvcA
          have hvb : G.edist (b i₀) v < ⊤ := by
            rw [SimpleGraph.edist_comm]
            exact lt_of_le_of_lt le_add_self ((pathSet_split_of_mem hG hvp).1.symm ▸ hwb_lt)
          have hva₁ : G.edist v a₁ < ⊤ := by
            rw [SimpleGraph.edist_comm]
            exact lt_of_le_of_lt le_self_add ((pathSet_split_of_mem hG hcp).1.symm ▸
              edist_lt_top_of_mem_pathSet hcp)
          exact hi₀_not
            (connClosure_of_edist_lt_top hvb (mem_connClosure_iff.mpr ⟨a₁, ha₁, hva₁⟩))
      have hadd1 := Set.ncard_sdiff_singleton_add_one (left_mem_pathSet_of_edist_lt_top hwb_lt)
        (finite_pathSet hG w (b i₀))
      rw [ncard_pathSet_eq_dist_add_one hG hwb_lt] at hadd1
      have hdist_r : G.dist w (b i₀) = r := Nat.cast_injective <| by
        rw [(exists_walk_of_edist_ne_top hwb_lt.ne).elim fun q _ ↦ q.reachable.coe_dist_eq_edist,
          SimpleGraph.edist_comm, hbw]
      have hr_le : r ≤ connSteinerRank G (insert w A) b := by
        have hnc := Set.ncard_le_ncard hsub_path
          ((finite_convClosure hG ((hA.insert w).union
            ((Set.finite_range b).inter_of_left _))).sdiff)
        rw [connSteinerRank_def]; omega
      rw [exactTupleRank_def, hm_new]
      exact hβ_le.trans (add_le_add_right (Nat.cast_le.mpr hr_le) _)

private lemma suRankGe_exactTupleRank_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) :
    SURankGe V (exactTupleRank G A b) ((Language.graph[[A]].completeTheory V).typeOf b) :=
  realizedForking_suRankGe (fun A b ↦ exactTupleRank G A b)
    (fun A b hA _ hβ ↦ exists_divides_step_exactTupleRank G hSg hM A hA b hβ)
    (exactTupleRank G A b) A b hA le_rfl

private lemma suRankGe_exactTupleRank_T_infty_dist {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) :
    SURankGe V (exactTupleRank G A b) ((distLang[[A]].completeTheory V).typeOf b) := by
  subst hSd; let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  refine realizedForking_suRankGe (fun A b ↦ exactTupleRank G A b) (fun A b hA β hβ ↦ ?_)
    (exactTupleRank G A b) A b hA le_rfl
  obtain ⟨B, d, φ, u, hAB, hBfin, huB, hreal, hdiv, hβ_le⟩ :=
    exists_divides_step_exactTupleRank G rfl
      ((distStructure_models_T_infty_dist_iff G).mp hM) A hA b hβ
  exact ⟨B, d, graphToDistLHom.onFormula φ, u, hAB, hBfin, huB,
    (realize_onFormula_graphToDistLHom G φ _).mpr hreal,
    dividesOver_graph_to_distLang G rfl rfl hdiv, hβ_le⟩

private lemma not_ordMorleyRankGeIn_finDistSpec_succ {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ) :
    ∀ (γ : Ordinal.{0}) {n : ℕ} (A : Set V) (hA : A.Finite) (b : Fin n → V),
      exactTupleRank G A b = γ →
      ¬ ((finDistSpec G A hA b).toAmbient).OrdMorleyRankGeIn V (γ + 1) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  intro γ; induction γ using WellFounded.induction (wellFounded_lt (α := Ordinal.{0})) with
  | h γ ih =>
    intro n A hA b hrank hge
    rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_succ_iff] at hge
    obtain ⟨y, hdisj, hy⟩ := hge 2; classical
    have hrep : ∀ j : Fin 2, ∃ ψ : Language.graph[[V]].Formula (Fin n),
        (y j : Set (Fin n → V)) = Set.ofPred ψ.Realize := fun j ↦ by
      obtain ⟨χ, hχ⟩ := (y j).2
      let uval : ↥(Set.univ : Set V) → V := Subtype.val
      let _ : (LHom.constantsOnMap uval).IsExpansionOn V := constantsOnMap_isExpansionOn rfl
      let _ : (Language.graph.lhomWithConstantsMap uval).IsExpansionOn V :=
        LHom.sumMap_isExpansionOn _ _ V
      exact ⟨(Language.graph.lhomWithConstantsMap uval).onFormula χ, hχ.trans (by ext a; simp)⟩
    let ψ : Fin 2 → Language.graph[[V]].Formula (Fin n) := fun j ↦ Classical.choose (hrep j)
    have hy_eq : ∀ j : Fin 2, y j = (ψ j).toDefinableSet V := fun j ↦
      SetLike.ext' (Classical.choose_spec (hrep j))
    let S : Finset V := Finset.univ.biUnion fun j : Fin 2 ↦
      (BoundedFormula.constantsVarsEquiv (ψ j)).freeVarFinset.biUnion (Sum.elim ({·}) fun _ ↦ ∅)
    let C : Set V := A ∪ (S : Set V)
    have hC : C.Finite := hA.union S.finite_toSet; have hAC : A ⊆ C := Set.subset_union_left
    have hC_card : #C < κ := by
      have : Finite ↥C := hC.to_subtype; exact (Cardinal.lt_aleph0_of_finite ↥C).trans_le hκ
    let idx (j : Fin 2) :
        ↥(BoundedFormula.constantsVarsEquiv (ψ j)).freeVarFinset → ↥C ⊕ Fin n := fun z ↦
      match z with
      | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩⟩)⟩
      | ⟨Sum.inr u, _⟩ => Sum.inr u
    let θ : Fin 2 → Language.graph[[C]].Formula (Fin n) := fun j ↦
      BoundedFormula.constantsVarsEquiv.symm
        ((BoundedFormula.constantsVarsEquiv (ψ j)).restrictFreeVar (idx j))
    have hθ_real : ∀ (j : Fin 2) (a : Fin n → V), (θ j).Realize a ↔ a ∈ y j := fun j a ↦ by
      rw [hy_eq j, Formula.mem_toDefinableSet_iff, Formula.Realize,
        ← BoundedFormula.realize_constantsVarsEquiv]
      dsimp only [θ]; rw [_root_.Equiv.apply_symm_apply]
      have hres := BoundedFormula.realize_restrictFreeVar
        (φ := BoundedFormula.constantsVarsEquiv (ψ j)) (f := idx j)
        (v := Sum.elim Subtype.val a) (xs := (default : Fin 0 → V))
        (Sum.elim (fun x : V ↦ (Language.graph.con x : V)) a) fun z ↦ by
          rcases z with ⟨_ | _, _⟩ <;> rfl
      exact hres.trans (BoundedFormula.realize_constantsVarsEquiv (φ := ψ j) (v := a)
        (xs := (default : Fin 0 → V)))
    have hθ_ge : ∀ j : Fin 2, ((θ j).toAmbient).OrdMorleyRankGeIn V γ := fun j ↦ by
      have hψ_ge : (ψ j).OrdMorleyRankGeIn V γ := by
        rw [Formula.ordMorleyRankGeIn_iff, ← hy_eq j]; exact (hy j).2
      exact (Formula.OrdMorleyRankGeIn.congr (φ := ψ j) (ψ := (θ j).toAmbient) fun a ↦ by
        rw [Formula.realize_toAmbient, hθ_real j a, hy_eq j, Formula.mem_toDefinableSet_iff]).mp
          hψ_ge
    have hex_b : ∀ j : Fin 2, ∃ bⱼ : Fin n → V, bⱼ ∈ y j ∧
        ((Language.graph[[C]].completeTheory V).typeOf bⱼ).OrdMorleyRankGeIn V C γ := fun j ↦ by
      obtain ⟨bⱼ, hbⱼ_θ, hbⱼ_tp⟩ :=
        (ordMorleyRankGeIn_iff_exists_type hSat hκ hC_card (θ j) γ).mp (hθ_ge j)
      exact ⟨bⱼ, (hθ_real j bⱼ).mp hbⱼ_θ, hbⱼ_tp⟩
    obtain ⟨b₀, hb₀_y, hb₀_tp⟩ := hex_b 0; obtain ⟨b₁, hb₁_y, hb₁_tp⟩ := hex_b 1
    have hspec_real : ∀ j (b' : Fin n → V), b' ∈ y j →
        @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure A _) _
          (finDistSpec G A hA b) b' := fun j b' hb' ↦ by
      have hle := (hy j).1 hb'
      rwa [Formula.mem_toDefinableSet_iff, Formula.realize_toAmbient] at hle
    have hinv_eq : ∀ b' : Fin n → V,
        @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure A _) _
          (finDistSpec G A hA b) b' →
        ((Language.graph[[C]].completeTheory V).typeOf b').OrdMorleyRankGeIn V C γ →
        nonConnComponentCount G C b' = nonConnComponentCount G A b ∧
          connSteinerRank G C b' = connSteinerRank G A b := by
      intro b' hb'_spec hb'_tp
      obtain ⟨h1, h2⟩ := (realize_finDistSpec_iff G A hA b b').mp hb'_spec
      have hm_le := nonConnComponentCount_le_of_finDist G hAC h1 h2
      have hrank_le : exactTupleRank G C b' ≤ γ := by
        rw [← hrank, exactTupleRank_def, exactTupleRank_def]
        rcases lt_or_eq_of_le hm_le.1 with hm_lt | hm_eq
        · exact ((mul_omega_add_nat_lt hm_lt).trans_le le_self_add).le
        · have hk_le : connSteinerRank G C b' ≤ connSteinerRank G A b := by
            obtain ⟨hnot_conn, _⟩ := hm_le.2 hm_eq
            let Ifin : Finset (Fin n) := Finset.univ.filter fun i ↦ b i ∈ connClosure G A
            have hIfin_eq : ∀ (f : Fin n → V) (S : Set V),
                (∀ i, f i ∈ connClosure G S ↔ b i ∈ connClosure G A) →
                S ∪ (Set.range f ∩ connClosure G S) = S ∪ f '' (Ifin : Set (Fin n)) :=
              fun f S hiff ↦ by
                ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
                  Finset.mem_coe, Ifin, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h ↦ h.elim Or.inl fun ⟨⟨i, hi⟩, hx⟩ ↦
                    Or.inr ⟨i, (hiff i).mp (hi ▸ hx), hi⟩,
                  fun h ↦ h.elim Or.inl fun ⟨i, hi, hix⟩ ↦
                    Or.inr ⟨⟨i, hix⟩, hix ▸ (hiff i).mpr hi⟩⟩
            have hstep := connSteinerRank_sdiff_le_of_finDist hG hA hC hAC h1 h2 ∅ (by simp) Ifin
              fun i hi ↦ (Finset.mem_filter.mp hi).2
            simp only [Finset.empty_union, Finset.coe_empty, Set.image_empty, Set.union_empty]
              at hstep
            rw [connSteinerRank_def, connSteinerRank_def,
              hIfin_eq b' C (fun i ↦ not_iff_not.mp (hnot_conn i)),
              hIfin_eq b A (fun _ ↦ Iff.rfl)]
            exact hstep
          rw [hm_eq]; exact add_le_add_right (Nat.cast_le.mpr hk_le) _
      rcases lt_or_eq_of_le hrank_le with hlt | heq
      · have hnot := ih (exactTupleRank G C b') hlt C hC b' rfl
        have hmem_spec : Formula.equivSentence (finDistSpec G C hC b') ∈
            (Language.graph[[C]].completeTheory V).typeOf b' := by
          rw [Theory.CompleteType.formula_mem_typeOf, realize_finDistSpec_iff]
          exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
        exact absurd (((hb'_tp.anti_left (Order.add_one_le_of_lt hlt))
          |> Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp) _ hmem_spec) hnot
      · rw [← hrank, exactTupleRank_def, exactTupleRank_def] at heq
        rcases lt_or_eq_of_le hm_le.1 with hm_lt | hm_eq
        · exact absurd heq (mul_omega_add_nat_lt hm_lt |>.trans_le le_self_add).ne
        · rw [hm_eq, add_right_inj, Nat.cast_inj] at heq; exact ⟨hm_eq, heq⟩
    have hinv0 := hinv_eq b₀ (hspec_real 0 b₀ hb₀_y) hb₀_tp
    have hinv1 := hinv_eq b₁ (hspec_real 1 b₁ hb₁_y) hb₁_tp
    have htp_eq := sameTupleTypeOver_of_eq_invariants G rfl hM hA hC hAC
      (hspec_real 0 b₀ hb₀_y) (hspec_real 1 b₁ hb₁_y) hinv0.1 hinv1.1 hinv0.2 hinv1.2
    have hb₁_y0 : b₁ ∈ y 0 := (hθ_real 0 b₁).mp ((sameTupleTypeOver_iff.mp htp_eq (θ 0)).mp
      ((hθ_real 0 b₀).mpr hb₀_y))
    have hbot : b₁ ∈ (⊥ : Language.graph.DefinableSet Set.univ (Fin n)) := by
      rw [← disjoint_iff.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))]; exact ⟨hb₁_y0, hb₁_y⟩
    exact hbot

/-- **Sharp Theorem 3.13 (`Language.graph`)**: in any nonempty $\kappa$-type-saturated model
`V ⊨ T_infty` (`ℵ₀ ≤ κ`), every finite tuple `b : Fin n → V` over a finite set `A : Set V` has
exact SU-rank and exact ordinal Morley rank equal to `exactTupleRank G A b`
($\omega \cdot m + k_A(\bar{b})$). -/
theorem hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) :
    HasSURank V ((Language.graph[[A]].completeTheory V).typeOf b) (exactTupleRank G A b) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf b)
        (exactTupleRank G A b) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hA_card : #A < κ := by
    have : Finite ↥A := hA.to_subtype; exact (Cardinal.lt_aleph0_of_finite ↥A).trans_le hκ
  refine hasSURank_and_hasTypeOrdMorleyRank_of_bounds hSat hκ hA_card
    (suRankGe_exactTupleRank_T_infty G rfl hM hA b) fun hsucc ↦ ?_
  have hmem : Formula.equivSentence (finDistSpec G A hA b) ∈
      (Language.graph[[A]].completeTheory V).typeOf b := by
    rw [Theory.CompleteType.formula_mem_typeOf, realize_finDistSpec_iff]
    exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  exact not_ordMorleyRankGeIn_finDistSpec_succ G rfl hM hSat hκ (exactTupleRank G A b) A hA b rfl
    (Theory.CompleteType.ordMorleyRankGeIn_iff_forall_formula.mp hsucc _ hmem)

/-- **Sharp Theorem 3.13 (`distLang`)**: in any nonempty $\kappa$-type-saturated model
`V ⊨ T_infty_dist` (`ℵ₀ ≤ κ`), every finite tuple `b : Fin n → V` over a finite set `A : Set V`
has exact SU-rank and exact ordinal Morley rank equal to `exactTupleRank G A b`. -/
theorem hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist)
    {κ : Cardinal.{_}} (hSat : distLang.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) :
    HasSURank V ((distLang[[A]].completeTheory V).typeOf b) (exactTupleRank G A b) ∧
      HasTypeOrdMorleyRank V A ((distLang[[A]].completeTheory V).typeOf b)
        (exactTupleRank G A b) := by
  subst hSd; let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have hMg : @Theory.Model Language.graph V G.structure T_infty :=
    (distStructure_models_T_infty_dist_iff G).mp hM
  have hSat_g : Language.graph.IsTypeSaturated V κ :=
    (isTypeSaturated_graph_iff_distLang G rfl rfl κ).mpr hSat
  have hA_card : #A < κ := by
    have : Finite ↥A := hA.to_subtype; exact (Cardinal.lt_aleph0_of_finite ↥A).trans_le hκ
  refine hasSURank_and_hasTypeOrdMorleyRank_of_bounds hSat hκ hA_card
    (suRankGe_exactTupleRank_T_infty_dist G rfl hM hA b) fun hsucc ↦ ?_
  have hbound := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hMg hSat_g hκ hA b
  exact (hasTypeOrdMorleyRank_iff.mp hbound.2).2
    ((typeOrdMorleyRankGeIn_graph_iff_dist G rfl rfl A b _).mpr hsucc)

private lemma convClosure_empty {V : Type*} (G : SimpleGraph V) : convClosure G ∅ = ∅ := by
  ext x; simp

private lemma convClosure_singleton {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (a : V) :
    convClosure G {a} = {a} := by
  ext x; simp only [mem_convClosure_iff, Set.mem_singleton_iff, exists_eq_left, pathSet_self hG]

private lemma edistToSet_singleton_self {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.edistToSet u {v} = G.edist u v :=
  le_antisymm (G.edistToSet_le_of_mem rfl) (G.le_edistToSet_iff.mpr fun _ h ↦ h ▸ le_rfl)

private lemma edistToSet_convClosure_lt_top_iff {V : Type*} (G : SimpleGraph V) (A : Set V)
    (b : V) : G.edistToSet b (convClosure G A) < ⊤ ↔ b ∈ connClosure G A := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hb ↦ by
    let ⟨a, ha, hba⟩ := mem_connClosure_iff.mp hb
    exact (G.edistToSet_le_of_mem (subset_convClosure G A ha)).trans_lt hba⟩
  by_contra hb_not
  have htop : ∀ c ∈ convClosure G A, G.edist b c = ⊤ := fun c hc ↦ by
    obtain ⟨a₁, ha₁, _, _, hcp⟩ := mem_convClosure_iff.mp hc
    obtain ⟨p, _, hpc⟩ := mem_pathSet_iff.mp hcp
    have hca₁ : G.edist c a₁ < ⊤ := by
      rw [SimpleGraph.edist_comm]
      exact lt_of_le_of_lt (p.takeUntil c hpc).edist_le (ENat.natCast_lt_top _)
    exact eq_top_iff.mpr (not_lt.mp fun hbc ↦
      hb_not (connClosure_of_edist_lt_top hbc (mem_connClosure_iff.mpr ⟨a₁, ha₁, hca₁⟩)))
  exact hlt.ne (eq_top_iff.mpr (G.le_edistToSet_iff.mpr fun c hc ↦ (htop c hc).ge))

private lemma edistToSet_convClosure_eq_top_iff {V : Type*} (G : SimpleGraph V) (A : Set V)
    (b : V) : G.edistToSet b (convClosure G A) = ⊤ ↔ b ∉ connClosure G A := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top]
  exact edistToSet_convClosure_lt_top_iff G A b

/-- On singletons `![b]` in an acyclic graph, `exactTupleRank G A ![b]` equals
`ordinalDist G b A`. -/
theorem exactTupleRank_singleton {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (A : Set V) (b : V) : exactTupleRank G A ![b] = ordinalDist G b A := by
  rw [exactTupleRank_def]; let _ := Classical.propDecidable
  by_cases hb : b ∈ connClosure G A
  · have hm : nonConnComponentCount G A ![b] = 0 := by
      rw [nonConnComponentCount_def]; dsimp only
      rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      intro i _; rw [Subsingleton.elim i 0]; simp only [Matrix.cons_val_zero, not_not]; exact hb
    have hset : A ∪ (Set.range ![b] ∩ connClosure G A) = insert b A := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_range, Fin.exists_fin_one,
        Matrix.cons_val_zero, Set.mem_insert_iff]
      exact ⟨fun h ↦ h.elim Or.inr fun ⟨rfl, _⟩ ↦ Or.inl rfl,
        fun h ↦ h.elim (fun hxb ↦ Or.inr ⟨hxb.symm, hxb ▸ hb⟩) Or.inl⟩
    have hlt := (edistToSet_convClosure_lt_top_iff G A b).mpr hb
    have hk : connSteinerRank G A ![b] = (G.edistToSet b (convClosure G A)).toNat := by
      rw [connSteinerRank_def, hset, ncard_convClosure_insert_sdiff hG A hlt]
    rw [hm, Nat.cast_zero, mul_zero, zero_add, hk]
    exact (ordinalDist_of_coe (ENat.natCast_toNat hlt.ne).symm).symm
  · have hm : nonConnComponentCount G A ![b] = 1 := by
      rw [nonConnComponentCount_def]; dsimp only
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ ![b] i ∉ connClosure G A) = {0} := by
        ext i; rw [Subsingleton.elim i 0]; simp [hb]
      rw [hfilt, Finset.image_singleton, Finset.card_singleton]
    have hset : Set.range ![b] ∩ connClosure G A = ∅ := by ext x; simp [hb]
    have hk : connSteinerRank G A ![b] = 0 := by
      rw [connSteinerRank_def, hset, Set.union_empty, Set.sdiff_self, Set.ncard_empty]
    rw [hm, Nat.cast_one, mul_one, hk, Nat.cast_zero, add_zero,
      ordinalDist_of_top ((edistToSet_convClosure_eq_top_iff G A b).mpr hb)]

/-! ## Section 2: Proposition 3.10 ($\mathrm{RM}(\mathcal{T}_\infty) = \omega$) -/

private lemma lhomWithConstantsMap_comp_morley {L : Language.{0, 0}} {α β γ : Type*}
    (g : β → γ) (f : α → β) :
    (L.lhomWithConstantsMap g).comp (L.lhomWithConstantsMap f) =
      L.lhomWithConstantsMap (g ∘ f) := by
  ext (_ | _) (_ | c) <;> first | rfl | exact isEmptyElim c

universe u in
private lemma not_ordMorleyRankGeIn_of_elemExt_exactTupleRank_lt {V : Type u} [Nonempty V]
    (G : SimpleGraph V) [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {A : Set V} (hA : A.Finite) {n : ℕ} (φ : Language.graph[[A]].Formula (Fin n))
    {γ : Ordinal.{0}}
    (hlt : ∀ (N : Type u) [Nonempty N] (G_N : SimpleGraph N)
      [SN : Language.graph.Structure N], G_N.structure = SN →
      @Theory.Model Language.graph N SN T_infty →
      ∀ (e : V ↪ₑ[Language.graph] N) (b : Fin n → N),
        ((Language.graph.lhomWithConstantsMap (fun a : ↥A ↦ e a.1)).onFormula φ).Realize b →
        exactTupleRank G_N (e '' A) b < γ) :
    ¬ (φ.toAmbient).OrdMorleyRankGeIn V γ := by
  subst hSg; let _ : Language.graph.Structure V := G.structure; intro hge
  obtain ⟨v₀⟩ := ‹Nonempty V›; have hinf := ((model_T_infty_iff G).mp hM).2
  have _ : Infinite V := Infinite.of_injective
    (fun k ↦ (Set.Infinite.natEmbedding _ (hinf v₀) k).1)
    fun _ _ h ↦ (Set.Infinite.natEmbedding _ (hinf v₀)).injective (Subtype.ext h)
  obtain ⟨N, sN, e, hsat, -⟩ :=
    Language.exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk Language.graph V
  let _ := sN; let κ : Cardinal.{u} := Order.succ (Cardinal.lift.{0} #V)
  have hSatN : Language.graph.IsTypeSaturated N κ := IsTypeSaturated.of_isLambdaSaturated hsat
  have hκ : ℵ₀ ≤ κ := by
    dsimp only [κ]; rw [Cardinal.lift_id']
    exact (Cardinal.aleph0_le_mk V).trans (Order.le_succ #V)
  have _ : Nonempty N := e.nonempty_iff.mpr inferInstance
  have hMN : N ⊨ T_infty := (Theory.model_iff _).mpr fun σ hσ ↦
    (e.map_sentence σ).mp (hM.realize_of_mem σ hσ)
  obtain ⟨G_N, hGN⟩ := structure_eq_fromRel_of_model_simpleGraph
    (hMN.mono (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  have heA : (e '' A).Finite := hA.image e
  have heA_card : #(e '' A) < κ := by
    have : Finite ↥(e '' A) := heA.to_subtype; exact (Cardinal.lt_aleph0_of_finite _).trans_le hκ
  have hgeN := Formula.OrdMorleyRankGeIn.mono_elementary_saturated hSatN hκ e heA_card φ hge
  let eA : ↥A → ↥(e '' A) := fun a ↦ ⟨e a.1, Set.mem_image_of_mem e a.2⟩
  let φN : Language.graph[[e '' A]].Formula (Fin n) :=
    (Language.graph.lhomWithConstantsMap eA).onFormula φ
  have hφN_eq : φN.toAmbient =
      (Language.graph.lhomWithConstantsMap (fun a : ↥A ↦ e a.1)).onFormula φ := by
    rw [Formula.toAmbient_def]
    change ((Language.graph.lhomWithConstantsMap Subtype.val).onBoundedFormula ∘
      (Language.graph.lhomWithConstantsMap eA).onBoundedFormula) φ = _
    rw [← LHom.comp_onBoundedFormula, lhomWithConstantsMap_comp_morley]; rfl
  obtain ⟨b, hb_real, hb_tp⟩ :=
    (ordMorleyRankGeIn_iff_exists_type hSatN hκ heA_card φN γ).mp (hφN_eq ▸ hgeN)
  rw [← Formula.realize_toAmbient, hφN_eq] at hb_real
  have hbound := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G_N hGN hMN hSatN hκ heA b
  exact (hasTypeOrdMorleyRank_iff.mp hbound.2).2
    (hb_tp.anti_left (Order.add_one_le_of_lt (hlt N G_N hGN hMN e b hb_real)))

private lemma ordMorleyRankGeIn_distAtom_T_infty {V : Type*} (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) (a : V) (k : ℕ) :
    ((graphDistFormula k (.inl (0 : Fin 1)) (.inr 0)).instParam ![a]).OrdMorleyRankGeIn V
      (k : Ordinal.{0}) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  have hconv := convClosure_singleton hG a
  refine (Formula.OrdMorleyRankGeIn.congr fun x ↦ ?_).mp
    (ordMorleyRankGeIn_avoidBranchSphere_T_infty G rfl hM k {a}
      (Set.finite_singleton a) hconv a (Set.mem_singleton a))
  rw [Formula.realize_toAmbient,
    realize_avoidBranchSphereFormula_iff G hG (Set.finite_singleton a) hconv
      (Set.mem_singleton a) k x,
    ← edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG (Set.mem_singleton a) k,
    Formula.realize_instParam, realize_graphDistFormula_iff_edist_eq,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
  refine ⟨fun h ↦ h.1, fun hed ↦ ⟨hed, ?_⟩⟩
  ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ by
    subst hv; exact ⟨right_mem_pathSet_of_edist_lt_top (hed ▸ ENat.natCast_lt_top k), rfl⟩⟩

/-- **Proposition 3.10 (`distAtom`, `Language.graph`)**: in any nonempty model `V ⊨ T_infty`,
every distance atom $D_k(x, a)$ (`k : ℕ`, `a : V`) has exact ordinal Morley rank `k`. -/
theorem hasOrdMorleyRankIn_distAtom_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) (a : V) (k : ℕ) :
    ((graphDistFormula k (.inl (0 : Fin 1)) (.inr 0)).instParam ![a]).HasOrdMorleyRankIn V
      (k : Ordinal.{0}) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  refine ⟨ordMorleyRankGeIn_distAtom_T_infty G rfl hM a k, fun hsucc ↦ ?_⟩
  let φa : Language.graph[[({a} : Set V)]].Formula (Fin 1) :=
    BoundedFormula.constantsVarsEquiv.symm
      (graphDistFormula k (.inl ⟨a, Set.mem_singleton a⟩) (.inr 0))
  have hiff : ∀ x : Fin 1 → V,
      ((graphDistFormula k (.inl (0 : Fin 1)) (.inr 0)).instParam ![a]).Realize x ↔
        (φa.toAmbient).Realize x := fun x ↦ by
    rw [Formula.realize_instParam, Formula.realize_toAmbient]
    have hφa : φa.Realize x ↔
        (graphDistFormula k (.inl (⟨a, Set.mem_singleton a⟩ : ↥({a} : Set V))) (.inr 0)).Realize
          (Sum.elim (fun c : ↥({a} : Set V) ↦ (c.1 : V)) x) := by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
      dsimp only [φa]; rw [_root_.Equiv.apply_symm_apply]; rfl
    rw [hφa, realize_graphDistFormula_iff_edist_eq, realize_graphDistFormula_iff_edist_eq]
    simp [SimpleGraph.edist_comm]
  refine not_ordMorleyRankGeIn_of_elemExt_exactTupleRank_lt G rfl hM (Set.finite_singleton a) φa
    (γ := (k : Ordinal.{0}) + 1) (fun N _ G_N _ hGN hMN e b hb ↦ ?_)
    ((Formula.OrdMorleyRankGeIn.congr hiff).mp hsucc)
  subst hGN; let _ : Language.graph.Structure N := G_N.structure
  have hGN_acyc : G_N.IsAcyclic := ((model_T_infty_iff G_N).mp hMN).1
  have hed : G_N.edist (b 0) (e a) = k := by
    let g : ↥({a} : Set V) → N := fun x ↦ e x.1
    let _ : (constantsOn ↥({a} : Set V)).Structure N := constantsOn.structure g
    let _ : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn rfl
    let _ : (Language.graph.lhomWithConstantsMap g).IsExpansionOn N :=
      LHom.sumMap_isExpansionOn _ _ N
    rw [LHom.realize_onFormula, Formula.Realize,
      ← BoundedFormula.realize_constantsVarsEquiv] at hb
    dsimp only [φa] at hb
    rwa [_root_.Equiv.apply_symm_apply, ← Formula.Realize,
      realize_graphDistFormula_iff_edist_eq, SimpleGraph.edist_comm] at hb
  have hbm : b = ![b 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [Set.image_singleton, hbm, exactTupleRank_singleton hGN_acyc {e a} (b 0),
    ordinalDist_of_coe (by rw [convClosure_singleton hGN_acyc (e a), edistToSet_singleton_self,
      hed])]
  exact Order.lt_add_one_iff.mpr le_rfl

/-- **Proposition 3.10 (`distAtom`, `distLang`)**: in any nonempty model `V ⊨ T_infty_dist`,
every distance atom $D_k(x, a)$ (`k : ℕ`, `a : V`) has exact ordinal Morley rank `k`. -/
theorem hasOrdMorleyRankIn_distAtom_T_infty_dist {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist) (a : V) (k : ℕ) :
    ((distAtomFormula k (.var (.inl (0 : Fin 1))) (.var (.inr 0))).instParam ![a]
      ).HasOrdMorleyRankIn V (k : Ordinal.{0}) := by
  subst hSd; let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  refine (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl
    (φ := (graphDistFormula k (.inl (0 : Fin 1)) (.inr 0)).instParam ![a])
    (ψ := (distAtomFormula k (.var (.inl (0 : Fin 1))) (.var (.inr 0))).instParam ![a])
    (fun x ↦ by
      rw [Formula.realize_instParam, Formula.realize_instParam,
        realize_graphDistFormula_iff_edist_eq, realize_distAtomFormula]; simp)
    (k : Ordinal.{0})).mp (hasOrdMorleyRankIn_distAtom_T_infty G rfl
      ((distStructure_models_T_infty_dist_iff G).mp hM) a k)

/-- **Proposition 3.10 ($\mathrm{RM}(\mathcal{T}_\infty) = \omega$, `Language.graph`)**: in any
nonempty model `V ⊨ T_infty`, the formula `⊤` in one variable has exact ordinal Morley rank `ω`.
-/
theorem hasOrdMorleyRankIn_top_T_infty {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) :
    (⊤ : Language.graph[[V]].Formula (Fin 1)).HasOrdMorleyRankIn V (ω : Ordinal.{0}) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  refine ⟨?_, fun hsucc ↦ ?_⟩
  · rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_limit_iff
      Ordinal.isSuccLimit_omega0]
    intro β hβ; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ; obtain ⟨a⟩ := ‹Nonempty V›
    exact Formula.ordMorleyRankGeIn_iff.mp
      ((ordMorleyRankGeIn_distAtom_T_infty G rfl hM a k).of_imp fun _ _ ↦ by simp)
  · let φ0 : Language.graph[[(∅ : Set V)]].Formula (Fin 1) := ⊤
    refine not_ordMorleyRankGeIn_of_elemExt_exactTupleRank_lt G rfl hM Set.finite_empty φ0
      (γ := ω + 1) (fun N _ G_N _ hGN hMN e b _ ↦ ?_)
      ((Formula.OrdMorleyRankGeIn.congr (fun _ ↦ by simp [φ0])).mp hsucc)
    have hGN_acyc : G_N.IsAcyclic := ((model_T_infty_iff G_N).mp (hGN ▸ hMN)).1
    have hbm : b = ![b 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [Set.image_empty, hbm, exactTupleRank_singleton hGN_acyc ∅ (b 0), ordinalDist_of_top (by
      rw [convClosure_empty]; exact eq_top_iff.mpr (G_N.le_edistToSet_iff.mpr fun _ h ↦ h.elim))]
    exact Order.lt_add_one_iff.mpr le_rfl

/-- **Proposition 3.10 ($\mathrm{RM}(\mathcal{T}_\infty) = \omega$, `distLang`)**: in any
nonempty model `V ⊨ T_infty_dist`, the formula `⊤` in one variable has exact ordinal Morley rank
`ω`. -/
theorem hasOrdMorleyRankIn_top_T_infty_dist {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist) :
    (⊤ : distLang[[V]].Formula (Fin 1)).HasOrdMorleyRankIn V (ω : Ordinal.{0}) := by
  subst hSd; let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  refine (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl
    (φ := (⊤ : Language.graph[[V]].Formula (Fin 1)))
    (ψ := (⊤ : distLang[[V]].Formula (Fin 1)))
    (fun _ ↦ by simp) (ω : Ordinal.{0})).mp
    (hasOrdMorleyRankIn_top_T_infty G rfl ((distStructure_models_T_infty_dist_iff G).mp hM))

/-- **Proposition 3.10 (`1`-variable type rank, `Language.graph`)**: in any nonempty
$\kappa$-type-saturated model `V ⊨ T_infty` (`ℵ₀ ≤ κ`), every `b : V` over a finite set `A`
(including `convClosure G A = A` / `acl`-closed sets) satisfies
`SU(b / A) = RM(b / A) = D(b / A)`. -/
theorem hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) (b : V) :
    HasSURank V ((Language.graph[[A]].completeTheory V).typeOf ![b]) (ordinalDist G b A) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf ![b])
        (ordinalDist G b A) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  simpa [exactTupleRank_singleton hG A b] using
    hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ hA ![b]

/-- **Proposition 3.10 (`1`-variable type rank, `distLang`)**: in any nonempty
$\kappa$-type-saturated model `V ⊨ T_infty_dist` (`ℵ₀ ≤ κ`), every `b : V` over a finite set `A`
satisfies `SU(b / A) = RM(b / A) = D(b / A)`. -/
theorem hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty_dist {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [Sd : distLang.Structure V] (hSd : distStructure G = Sd)
    (hM : @Theory.Model distLang V Sd T_infty_dist)
    {κ : Cardinal.{_}} (hSat : distLang.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) (b : V) :
    HasSURank V ((distLang[[A]].completeTheory V).typeOf ![b]) (ordinalDist G b A) ∧
      HasTypeOrdMorleyRank V A ((distLang[[A]].completeTheory V).typeOf ![b])
        (ordinalDist G b A) := by
  subst hSd; let _ : distLang.Structure V := distStructure G
  have hG : G.IsAcyclic :=
    ((model_T_infty_iff G).mp ((distStructure_models_T_infty_dist_iff G).mp hM)).1
  simpa [exactTupleRank_singleton hG A b] using
    hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist G rfl hM hSat hκ hA ![b]

/-! ## Section 3: Counterexamples to Literal Lemma 3.12 and Theorem 3.13 -/

private noncomputable def pairBranchFormula {V : Type*} (G : SimpleGraph V) (C : Set V)
    (hC : C.Finite) (c : V) (hc : c ∈ C) (n k : ℕ) :
    Language.graph[[C]].Formula (Fin 2) :=
  (avoidBranchSphereFormula G C hC c hc n).relabel (fun _ : Fin 1 ↦ (0 : Fin 2)) ⊓
    (Language.graph.lhomWithConstants C).onFormula (graphDistFormula k 0 1)

private lemma realize_pairBranchFormula_iff {V : Type*} (G : SimpleGraph V) (hG : G.IsAcyclic)
    {C : Set V} (hC : C.Finite) (hconv : convClosure G C = C) {c : V} (hc : c ∈ C)
    (n k : ℕ) (x : Fin 2 → V) :
    @Formula.Realize _ V (@withConstantsStructure Language.graph V G.structure C _) _
      (pairBranchFormula G C hC c hc n k) x ↔
      x 0 ∈ G.avoidBranchSphere c n C ∧ G.edist (x 0) (x 1) = k := by
  let _ : Language.graph.Structure V := G.structure
  let _ := @withConstantsStructure Language.graph V G.structure C _
  simp only [pairBranchFormula, Formula.realize_inf, Formula.realize_relabel,
    LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq]
  rw [realize_avoidBranchSphereFormula_iff G hG hC hconv hc n]; rfl

private lemma ordMorleyRankGeIn_pairBranchFormula_T_infty {V : Type*} (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) :
    ∀ (n k : ℕ) (C : Set V) (hC : C.Finite), convClosure G C = C → ∀ (c : V) (hc : c ∈ C),
      ((pairBranchFormula G C hC c hc n k).toAmbient).OrdMorleyRankGeIn V (n : Ordinal.{0}) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  intro n k; induction n with
  | zero =>
    intro C hC hconv c hc; rw [Nat.cast_zero, Formula.ordMorleyRankGeIn_zero_iff]
    obtain ⟨w, hw⟩ :=
      nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf Set.finite_empty c k
    refine ⟨![c, w], ?_⟩
    rw [Formula.realize_toAmbient, realize_pairBranchFormula_iff G hG hC hconv hc 0 k]
    exact ⟨by rw [avoidBranchSphere_zero]; rfl, (mem_avoidBranchSphere_iff.mp hw).1⟩
  | succ n ih =>
    intro C hC hconv c hc
    rw [Nat.cast_add_one, Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_succ_iff]
    intro m; let emb := ((hinf c).sdiff hC).natEmbedding
    let w : Fin m → V := fun i ↦ (emb i.1).1
    have hw_inj : Function.Injective w := fun _ _ h ↦ Fin.ext (emb.injective (Subtype.ext h))
    have hw_adj : ∀ i, G.Adj c (w i) := fun i ↦ (emb i.1).2.1
    have hw_not : ∀ i, w i ∉ C := fun i ↦ (emb i.1).2.2
    let Cᵢ (i : Fin m) : Set V := insert (w i) C
    have hCᵢ : ∀ i, (Cᵢ i).Finite := fun i ↦ hC.insert (w i)
    have hconvᵢ : ∀ i, convClosure G (Cᵢ i) = Cᵢ i := fun i ↦
      convClosure_insert_neighbor hG hconv hc (hw_adj i) (hw_not i)
    refine ⟨fun i ↦ ((pairBranchFormula G (Cᵢ i) (hCᵢ i) (w i) (Set.mem_insert _ _) n k
        ).toAmbient).toDefinableSet V, fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [Function.onFun, disjoint_iff, ← Formula.toDefinableSet_bot, SetLike.ext_iff]; intro x
      simp only [Language.DefinableSet.mem_inf, Formula.mem_toDefinableSet_iff,
        Formula.realize_toAmbient, realize_pairBranchFormula_iff G hG (hCᵢ _) (hconvᵢ _),
        Formula.realize_bot, iff_false]
      rintro ⟨⟨hi, -⟩, ⟨hj, -⟩⟩
      exact hij (hw_inj (first_step_unique_in_pathSet_local hG (hw_adj i) (hw_adj j)
        (avoidBranchSphere_step hG hc (hw_adj i) (hw_not i) hi).2
        (avoidBranchSphere_step hG hc (hw_adj j) (hw_not j) hj).2))
    · rw [Formula.toDefinableSet_le_iff]; intro x hx
      rw [Formula.realize_toAmbient, realize_pairBranchFormula_iff G hG (hCᵢ i) (hconvᵢ i)] at hx
      rw [Formula.realize_toAmbient, realize_pairBranchFormula_iff G hG hC hconv hc (n + 1) k]
      exact ⟨(avoidBranchSphere_step hG hc (hw_adj i) (hw_not i) hx.1).1, hx.2⟩
    · rw [← Formula.ordMorleyRankGeIn_iff]
      exact ih (Cᵢ i) (hCᵢ i) (hconvᵢ i) (w i) (Set.mem_insert _ _)

private lemma exactTupleRank_pair_empty_eq_omega {V : Type*} (G : SimpleGraph V) (b : Fin 2 → V)
    (hfin : G.edist (b 0) (b 1) < ⊤) : exactTupleRank G ∅ b = ω := by
  let _ := Classical.propDecidable
  have hm : nonConnComponentCount G ∅ b = 1 := by
    rw [nonConnComponentCount_def]; dsimp only
    have hS : (Finset.univ.filter fun i : Fin 2 ↦ b i ∉ connClosure G ∅) = Finset.univ := by
      ext i; simp [mem_connClosure_iff]
    have hcl : ∀ i : Fin 2, (Finset.univ.filter fun j : Fin 2 ↦ G.edist (b i) (b j) < ⊤) =
        Finset.univ := fun i ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        fin_cases i <;> fin_cases j
        · simp [SimpleGraph.edist_self]
        · exact hfin
        · rwa [SimpleGraph.edist_comm]
        · simp [SimpleGraph.edist_self]⟩
    rw [hS]; simp_rw [hcl]; rw [Finset.image_const Finset.univ_nonempty, Finset.card_singleton]
  have hk : connSteinerRank G ∅ b = 0 := by
    rw [connSteinerRank_def,
      show Set.range b ∩ connClosure G ∅ = ∅ by ext x; simp [mem_connClosure_iff],
      Set.union_empty, Set.sdiff_self, Set.ncard_empty]
  rw [exactTupleRank_def, hm, Nat.cast_one, mul_one, hk, Nat.cast_zero, add_zero]

/-- For every nonempty model `V ⊨ T_infty` and `k : ℕ`, the two-variable distance formula
$D_k(x_0, x_1)$ has exact ordinal Morley rank `ω`. -/
theorem hasOrdMorleyRankIn_distPair_eq_omega {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) (k : ℕ) :
    ((Language.graph.lhomWithConstants V).onFormula
      (graphDistFormula k (0 : Fin 2) 1)).HasOrdMorleyRankIn V (ω : Ordinal.{0}) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  refine ⟨?_, fun hsucc ↦ ?_⟩
  · rw [Formula.ordMorleyRankGeIn_iff, BooleanAlgebra.ordMorleyRankGe_limit_iff
      Ordinal.isSuccLimit_omega0]
    intro β hβ; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ; obtain ⟨a⟩ := ‹Nonempty V›
    have hconv := convClosure_singleton hG a
    exact Formula.ordMorleyRankGeIn_iff.mp <|
      (ordMorleyRankGeIn_pairBranchFormula_T_infty G rfl hM n k {a} (Set.finite_singleton a) hconv
        a (Set.mem_singleton a)).of_imp fun x hx ↦ by
        rw [Formula.realize_toAmbient, realize_pairBranchFormula_iff G hG (Set.finite_singleton a)
          hconv (Set.mem_singleton a) n k] at hx
        rw [LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq]; exact hx.2
  · let φ0 : Language.graph[[(∅ : Set V)]].Formula (Fin 2) :=
      (Language.graph.lhomWithConstants (∅ : Set V)).onFormula (graphDistFormula k 0 1)
    refine not_ordMorleyRankGeIn_of_elemExt_exactTupleRank_lt G rfl hM Set.finite_empty φ0
      (γ := ω + 1) (fun N _ G_N _ hGN hMN e b hb ↦ ?_)
      ((Formula.OrdMorleyRankGeIn.congr (fun x ↦ by
        rw [Formula.realize_toAmbient, LHom.realize_onFormula, LHom.realize_onFormula])).mp hsucc)
    subst hGN; let _ : Language.graph.Structure N := G_N.structure
    have hed : G_N.edist (b 0) (b 1) = k := by
      let g : ↥(∅ : Set V) → N := fun x ↦ e x.1
      let _ : (constantsOn ↥(∅ : Set V)).Structure N := constantsOn.structure g
      let _ : (LHom.constantsOnMap g).IsExpansionOn N := constantsOnMap_isExpansionOn rfl
      let _ : (Language.graph.lhomWithConstantsMap g).IsExpansionOn N :=
        LHom.sumMap_isExpansionOn _ _ N
      rwa [LHom.realize_onFormula, LHom.realize_onFormula,
        realize_graphDistFormula_iff_edist_eq] at hb
    rw [Set.image_empty, exactTupleRank_pair_empty_eq_omega G_N b (hed ▸ ENat.natCast_lt_top k)]
    exact Order.lt_add_one_iff.mpr le_rfl

/-- **Distance-1 pair Morley rank** (`Language.graph` and `distLang`): in any nonempty model
`V ⊨ T_infty`, the adjacency / distance-`1` pair formula has exact ordinal Morley rank `ω`
(rather than `ω + 1`). -/
theorem ordMorleyRank_dist_one_pair_eq_omega {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty) :
    ((Language.graph.lhomWithConstants V).onFormula
        (graphDistFormula 1 (0 : Fin 2) 1)).HasOrdMorleyRankIn V (ω : Ordinal.{0}) ∧
      ((Language.graph.lhomWithConstants V).onFormula
        (Relations.formula₂ adj (Term.var (0 : Fin 2)) (Term.var 1))).HasOrdMorleyRankIn V
        (ω : Ordinal.{0}) ∧
      (let _ := distStructure G
       ((distLang.lhomWithConstants V).onFormula
         (distAtomFormula 1 (Term.var (0 : Fin 2)) (Term.var 1))).HasOrdMorleyRankIn V
         (ω : Ordinal.{0})) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  have h1 := hasOrdMorleyRankIn_distPair_eq_omega G rfl hM 1
  have h2 : ((Language.graph.lhomWithConstants V).onFormula
      (Relations.formula₂ adj (Term.var (0 : Fin 2)) (Term.var 1))).HasOrdMorleyRankIn V
      (ω : Ordinal.{0}) := by
    have hiff : ∀ x : Fin 2 → V,
        ((Language.graph.lhomWithConstants V).onFormula
          (graphDistFormula 1 (0 : Fin 2) 1)).Realize x ↔
        ((Language.graph.lhomWithConstants V).onFormula
          (Relations.formula₂ adj (Term.var (0 : Fin 2)) (Term.var 1))).Realize x := fun x ↦ by
      simp only [LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq,
        Formula.realize_rel₂, Term.realize_var]; exact edist_eq_one_iff_adj
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at h1 ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hiff).mp h1.1,
      fun h ↦ h1.2 ((Formula.OrdMorleyRankGeIn.congr hiff).mpr h)⟩
  refine ⟨h1, h2, (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl
    (φ := (Language.graph.lhomWithConstants V).onFormula (graphDistFormula 1 (0 : Fin 2) 1))
    (ψ := (distLang.lhomWithConstants V).onFormula
      (distAtomFormula 1 (Term.var (0 : Fin 2)) (Term.var 1)))
    (fun x ↦ by
      rw [LHom.realize_onFormula, LHom.realize_onFormula, realize_graphDistFormula_iff_edist_eq,
        realize_distAtomFormula]; simp) (ω : Ordinal.{0})).mp h1⟩

/-- **Counterexample to Literal Lemma 3.12 & Theorem 3.13**: in any $\aleph_1$-saturated model
`V ⊨ T_infty`, choosing adjacent
vertices `b, c : V` over `A = ∅` gives `D(b / ∅) = ω`, `D(c / {b}) = 1`, and `RM(b / ∅) = ω`,
yet `SU(b, c / ∅) = RM(b, c / ∅) = ω ≠ ω + 1 = ω ⊕ 1`. -/
theorem counterexample_lemma_3_12_and_thm_3_13 :
    ∃ (V : Type) (sV : Language.graph.Structure V) (_ : Nonempty V) (G : SimpleGraph V),
      G.structure = sV ∧ let _ := sV; V ⊨ T_infty ∧ Language.graph.IsTypeSaturated V ℵ₁ ∧
      ∃ b c : V, G.Adj b c ∧ ordinalDist G b ∅ = ω ∧ ordinalDist G c {b} = 1 ∧
      exactTupleRank G ∅ ![b, c] = ω ∧
      HasSURank V ((Language.graph[[(∅ : Set V)]].completeTheory V).typeOf ![b, c])
        (ω : Ordinal.{0}) ∧
      HasTypeOrdMorleyRank V (∅ : Set V)
        ((Language.graph[[(∅ : Set V)]].completeTheory V).typeOf ![b, c]) (ω : Ordinal.{0}) ∧
      HasTypeOrdMorleyRank V (∅ : Set V)
        ((Language.graph[[(∅ : Set V)]].completeTheory V).typeOf ![b]) (ω : Ordinal.{0}) ∧
      tupleOrdinalDist G ∅ ![b, c] = ω + 1 ∧
      exactTupleRank G ∅ ![b, c] ≠ tupleOrdinalDist G ∅ ![b, c] ∧
      Ordinal.nadd ω 1 ≠ ω := by
  have hsat_T : T_infty.IsSatisfiable := ⟨@Theory.ModelType.mk _ _ (List ℕ)
    GammaInftyGraph.structure gammaInftyGraph_models_T_infty ⟨[]⟩⟩
  obtain ⟨V, sV, hne, hM, hlam⟩ := hsat_T.exists_model_isLambdaSaturated_aleph1
  let _ := sV; let _ := hne
  have hSat : Language.graph.IsTypeSaturated V ℵ₁ := IsTypeSaturated.of_isLambdaSaturated hlam
  obtain ⟨G, hGstr⟩ := structure_eq_fromRel_of_model_simpleGraph
    (hM.mono (by rw [T_infty_def]; exact Set.subset_union_left.trans Set.subset_union_left))
  subst hGstr; obtain ⟨hG, hinf⟩ := (model_T_infty_iff G).mp hM
  obtain ⟨b⟩ := hne; obtain ⟨c, hadj⟩ := (hinf b).nonempty
  have hdb : ordinalDist G b ∅ = ω := ordinalDist_of_top (by
    rw [convClosure_empty]; exact eq_top_iff.mpr (G.le_edistToSet_iff.mpr fun _ h ↦ h.elim))
  have hdc : ordinalDist G c {b} = 1 := (ordinalDist_of_coe (by
    rw [convClosure_singleton hG b, edistToSet_singleton_self, Nat.cast_one,
      edist_eq_one_iff_adj]; exact hadj.symm)).trans Nat.cast_one
  have hexact : exactTupleRank G ∅ ![b, c] = ω := exactTupleRank_pair_empty_eq_omega G ![b, c]
    ((edist_eq_one_iff_adj.mpr hadj) ▸ ENat.one_lt_top)
  have hκ : (ℵ₀ : Cardinal.{0}) ≤ ℵ₁ := Cardinal.aleph0_le_aleph 1
  have hbc_ranks :=
    hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ Set.finite_empty ![b, c]
  have hb_ranks :=
    hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty G rfl hM hSat hκ Set.finite_empty b
  rw [hexact] at hbc_ranks; rw [hdb] at hb_ranks
  have htuple : tupleOrdinalDist G ∅ ![b, c] = ω + 1 := by
    have hinit : (![b, c] : Fin 2 → V) ∘ Fin.castSucc = ![b] :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    have hrng1 : Set.range (![b] : Fin 1 → V) = {b} := by ext x; simp
    rw [tupleOrdinalDist_succ, hinit, tupleOrdinalDist_succ, tupleOrdinalDist_zero,
      Ordinal.zero_nadd, Set.range_eq_empty, hrng1, Set.empty_union, Set.empty_union,
      show (![b] (Fin.last 0)) = b from rfl, hdb,
      show (![b, c] : Fin 2 → V) (Fin.last 1) = c from rfl, hdc, Ordinal.nadd_one]
  exact ⟨V, G.structure, ⟨b⟩, G, rfl, hM, hSat, b, c, hadj, hdb, hdc, hexact, hbc_ranks.1,
    hbc_ranks.2, hb_ranks.2, htuple,
    by rw [hexact, htuple]; exact (Order.lt_add_one_iff.mpr le_rfl).ne,
    by rw [Ordinal.nadd_one]; exact (Order.lt_add_one_iff.mpr le_rfl).ne'⟩

/-! ## Section 4: Repaired Subcases of Lemma 3.12 and Theorem 3.13 -/

private lemma range_snoc {V : Type*} {n : ℕ} (b : Fin n → V) (c : V) :
    Set.range (Fin.snoc b c) = insert c (Set.range b) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inl (by rw [Fin.snoc_last] at h; exact h.symm))
      (fun i₀ h ↦ Or.inr ⟨i₀, by rwa [Fin.snoc_castSucc] at h⟩) i hi,
    fun h ↦ h.elim (fun h ↦ ⟨Fin.last n, by rw [Fin.snoc_last, h]⟩)
      fun ⟨i, h⟩ ↦ ⟨Fin.castSucc i, by rw [Fin.snoc_castSucc, h]⟩⟩

private lemma card_image_snoc_cast_eq {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin n → V) (c : V) (hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤) :
    let _ := Classical.propDecidable
    let bc : Fin (n + 1) → V := Fin.snoc b c
    let cl_b := fun i : Fin n ↦ Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤
    let cl_bc := fun i : Fin (n + 1) ↦
      Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤
    ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
        (fun i ↦ cl_bc i.castSucc)) =
      ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image cl_b).image
        (Finset.image Fin.castSucc) ∧
    Function.Injective (Finset.image (Fin.castSucc : Fin n → Fin (n + 1))) := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hcl : ∀ i : Fin n, b i ∉ connClosure G A →
      (Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i.castSucc) (bc j) < ⊤) =
      Finset.image Fin.castSucc (Finset.univ.filter fun j : Fin n ↦ G.edist (b i) (b j) < ⊤) := by
    intro i hi; ext j; induction j using Fin.lastCases with
    | last =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bc, Fin.snoc_castSucc,
        Fin.snoc_last, Finset.mem_image, hlast i hi, lt_self_iff_false, false_iff, not_exists,
        not_and]
      exact fun k _ ↦ (Fin.castSucc_lt_last k).ne
    | cast j₀ =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bc, Fin.snoc_castSucc,
        Finset.mem_image]
      exact ⟨fun hlt ↦ ⟨j₀, hlt, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ Fin.castSucc_injective _ hkj ▸ hk⟩
  refine ⟨?_, fun _ _ h ↦ Finset.ext fun x ↦ ?_⟩
  · ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, (hcl i hi).symm.trans heq⟩,
      fun ⟨_, ⟨i, hi, ht⟩, heq⟩ ↦ ⟨i, hi, (hcl i hi).trans (ht ▸ heq)⟩⟩
  · exact ⟨fun hx ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem _ hx)
        Fin.castSucc_injective _ hyx ▸ hy,
      fun hx ↦ let ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem _ hx)
        Fin.castSucc_injective _ hyx ▸ hy⟩

private lemma exactTupleRank_snoc_of_mem_connClosure {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) {c : V}
    (hc : c ∈ connClosure G A) :
    exactTupleRank G A (Fin.snoc b c) =
      Ordinal.nadd (exactTupleRank G A b) (ordinalDist G c (A ∪ Set.range b)) := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤ := fun i hi ↦
    edist_eq_top_of_not_connClosure hi hc
  obtain ⟨himg_eq, hinj⟩ := card_image_snoc_cast_eq G A b c hlast
  have hm : nonConnComponentCount G A bc = nonConnComponentCount G A b := by
    rw [nonConnComponentCount_def, nonConnComponentCount_def]; dsimp only
    have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤) =
        (Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦
            G.edist (bc i.castSucc) (bc j) < ⊤) := by
      ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨i₀, hi₀, heq⟩ ↦ ⟨i₀.castSucc, by simpa [bc] using hi₀, heq⟩⟩
      rintro ⟨i, hi, rfl⟩; induction i using Fin.lastCases with
      | last => exact absurd hc (by simpa [bc] using hi)
      | cast i₀ => exact ⟨i₀, by simpa [bc] using hi, rfl⟩
    rw [himg, himg_eq, Finset.card_image_of_injective _ hinj]
  let S := A ∪ (Set.range b ∩ connClosure G A)
  have hS_fin : S.Finite := hA.union ((Set.finite_range b).inter_of_left _)
  have hset_snoc : A ∪ (Set.range bc ∩ connClosure G A) = insert c S := by
    rw [show Set.range bc = insert c (Set.range b) from range_snoc b c]
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, S]
    exact ⟨fun h ↦ h.elim (fun hxA ↦ Or.inr (Or.inl hxA)) fun ⟨hx, hxc⟩ ↦
        hx.elim (fun rfl ↦ Or.inl rfl) fun hxb ↦ Or.inr (Or.inr ⟨hxb, hxc⟩),
      fun h ↦ h.elim (fun hxc ↦ Or.inr ⟨Or.inl hxc, hxc ▸ hc⟩) fun h' ↦
        h'.elim Or.inl fun ⟨hxb, hxc⟩ ↦ Or.inr ⟨Or.inr hxb, hxc⟩⟩
  have hltS : G.edistToSet c (convClosure G S) < ⊤ :=
    let ⟨a, ha, hca⟩ := mem_connClosure_iff.mp hc
    (G.edistToSet_le_of_mem (subset_convClosure G S (Or.inl ha))).trans_lt hca
  have hdist_eq : G.edistToSet c (convClosure G S) =
      G.edistToSet c (convClosure G (A ∪ Set.range b)) := by
    refine le_antisymm ?_ (G.le_edistToSet_iff.mpr fun x hx ↦ G.edistToSet_le_of_mem
      (convClosure_mono (Set.union_subset_union_right A Set.inter_subset_left) hx))
    rw [G.le_edistToSet_iff]; intro x hx
    by_cases hxc : G.edist c x < ⊤
    · have hx_conn : x ∈ connClosure G A :=
        connClosure_of_edist_lt_top (by rwa [SimpleGraph.edist_comm]) hc
      exact G.edistToSet_le_of_mem (convClosure_inter_connClosure A (Set.range b) ▸ ⟨hx, hx_conn⟩)
    · exact hltS.le.trans (not_lt.mp hxc)
  have hk : connSteinerRank G A bc =
      connSteinerRank G A b + (G.edistToSet c (convClosure G (A ∪ Set.range b))).toNat := by
    rw [connSteinerRank_def, connSteinerRank_def, hset_snoc,
      ncard_sdiff_split (convClosure_mono Set.subset_union_left)
        (convClosure_mono (Set.subset_insert c S)) (finite_convClosure hG (hS_fin.insert c)),
      ncard_convClosure_insert_sdiff hG S hltS, hdist_eq]
  rw [exactTupleRank_def, exactTupleRank_def, hm, hk,
    ordinalDist_of_coe (ENat.natCast_toNat (hdist_eq ▸ hltS).ne).symm,
    Nat.cast_add, ← add_assoc, Ordinal.nadd_natCast]

private lemma exactTupleRank_snoc_of_edist_eq_top {V : Type*} {G : SimpleGraph V}
    {A : Set V} {n : ℕ} (b : Fin n → V) {c : V}
    (hc : c ∉ connClosure G A) (hed : ∀ i : Fin n, G.edist c (b i) = ⊤) :
    exactTupleRank G A (Fin.snoc b c) = Ordinal.nadd (exactTupleRank G A b) ω ∧
      ordinalDist G c (A ∪ Set.range b) = ω := by
  let _ := Classical.propDecidable; let bc : Fin (n + 1) → V := Fin.snoc b c
  have hlast : ∀ i : Fin n, b i ∉ connClosure G A → G.edist (b i) c = ⊤ := fun i _ ↦ by
    rw [SimpleGraph.edist_comm]; exact hed i
  obtain ⟨himg_eq, hinj⟩ := card_image_snoc_cast_eq G A b c hlast
  have hm : nonConnComponentCount G A bc = nonConnComponentCount G A b + 1 := by
    rw [nonConnComponentCount_def, nonConnComponentCount_def]; dsimp only
    have hcl_last : (Finset.univ.filter fun j : Fin (n + 1) ↦
        G.edist (bc (Fin.last n)) (bc j) < ⊤) = {Fin.last n} := by
      ext j; induction j using Fin.lastCases with
      | last => simp [SimpleGraph.edist_self]
      | cast j₀ =>
        simp [bc, Fin.snoc_last, Fin.snoc_castSucc, hed j₀, (Fin.castSucc_lt_last j₀).ne]
    have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ bc i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦ G.edist (bc i) (bc j) < ⊤) =
        insert {Fin.last n} ((Finset.univ.filter fun i : Fin n ↦ b i ∉ connClosure G A).image
          (fun i ↦ Finset.univ.filter fun j : Fin (n + 1) ↦
            G.edist (bc i.castSucc) (bc j) < ⊤)) := by
      ext s; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨Fin.last n, by simpa [bc] using hc, h ▸ hcl_last⟩)
        fun ⟨i₀, hi₀, heq⟩ ↦ ⟨i₀.castSucc, by simpa [bc] using hi₀, heq⟩⟩
      rintro ⟨i, hi, rfl⟩; induction i using Fin.lastCases with
      | last => exact Or.inl hcl_last
      | cast i₀ => exact Or.inr ⟨i₀, by simpa [bc] using hi, rfl⟩
    rw [himg, Finset.card_insert_of_notMem (by
      rw [himg_eq]; simp only [Finset.mem_image, not_exists, not_and]; rintro t - ht
      rcases Finset.mem_image.mp (ht.symm ▸ Finset.mem_singleton_self _) with ⟨k, -, hk⟩
      exact (Fin.castSucc_lt_last k).ne hk), himg_eq, Finset.card_image_of_injective _ hinj]
  have hset : Set.range bc ∩ connClosure G A = Set.range b ∩ connClosure G A := by
    rw [show Set.range bc = insert c (Set.range b) from range_snoc b c]
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    exact ⟨fun ⟨hx, hxc⟩ ↦ ⟨hx.elim (fun heq ↦ absurd (heq ▸ hxc) hc) id, hxc⟩,
      fun ⟨hx, hxc⟩ ↦ ⟨Or.inr hx, hxc⟩⟩
  have hk : connSteinerRank G A bc = connSteinerRank G A b := by
    rw [connSteinerRank_def, connSteinerRank_def, hset]
  have hc_not : c ∉ connClosure G (A ∪ Set.range b) := fun hmem ↦ by
    obtain ⟨x, hxA | ⟨i, rfl⟩, hcx⟩ := mem_connClosure_iff.mp hmem
    · exact hc (mem_connClosure_iff.mpr ⟨x, hxA, hcx⟩)
    · exact absurd (hed i ▸ hcx) (lt_irrefl _)
  refine ⟨?_, ordinalDist_of_top ((edistToSet_convClosure_eq_top_iff G _ c).mpr hc_not)⟩
  rw [exactTupleRank_def, exactTupleRank_def, hm, hk]
  have hmul : Ordinal.nadd (ω * (nonConnComponentCount G A b : Ordinal.{0})) ω =
      ω * ((nonConnComponentCount G A b + 1 : ℕ) : Ordinal.{0}) := by
    simpa [Ordinal.opow_one] using
      Ordinal.nadd_omega0_opow_mul_natCast (1 : Ordinal.{0}) (nonConnComponentCount G A b) 1
  rw [← hmul, ← Ordinal.nadd_natCast, Ordinal.nadd_right_comm, Ordinal.nadd_natCast]

private lemma exactTupleRank_eq_tupleOrdinalDist_of_distinct_nonConnComponents {V : Type*}
    {G : SimpleGraph V} (hG : G.IsAcyclic) {A : Set V} (hA : A.Finite) :
    ∀ {n : ℕ} (b : Fin n → V),
      (∀ i j : Fin n, i ≠ j → b i ∉ connClosure G A → b j ∉ connClosure G A →
        G.edist (b i) (b j) = ⊤) →
      exactTupleRank G A b = tupleOrdinalDist G A b
  | 0, b, _ => by rw [exactTupleRank_zero, tupleOrdinalDist_zero]
  | n + 1, b, hdist => by
    let b' : Fin n → V := Fin.init b; let c : V := b (Fin.last n)
    have hdist' : ∀ i j : Fin n, i ≠ j → b' i ∉ connClosure G A → b' j ∉ connClosure G A →
        G.edist (b' i) (b' j) = ⊤ := fun i j hij hi hj ↦
      hdist i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective _ h)) hi hj
    have hstep : exactTupleRank G A b =
        Ordinal.nadd (exactTupleRank G A b') (ordinalDist G c (A ∪ Set.range b')) := by
      rw [← Fin.snoc_init_self b]
      by_cases hc : c ∈ connClosure G A
      · exact exactTupleRank_snoc_of_mem_connClosure hG hA b' hc
      · have hed : ∀ i : Fin n, G.edist c (b' i) = ⊤ := fun i ↦ by
          by_cases hbi : b' i ∈ connClosure G A
          · exact edist_eq_top_of_not_connClosure hc hbi
          · exact hdist (Fin.last n) i.castSucc (Fin.castSucc_lt_last i).ne.symm hc hbi
        have hex := exactTupleRank_snoc_of_edist_eq_top b' hc hed
        exact hex.1.trans (by rw [hex.2])
    rw [hstep, exactTupleRank_eq_tupleOrdinalDist_of_distinct_nonConnComponents hG hA b' hdist']
    exact (tupleOrdinalDist_succ G A b).symm

/-- **Repaired Lemma 3.12 (base-connected extension)**: if `c ∈ connClosure G A` and
`D(c / A ∪ range b) = 1` in a nonempty $\kappa$-type-saturated model `V ⊨ T_infty` (`ℵ₀ ≤ κ`,
`A` finite), then `exactTupleRank G A (Fin.snoc b c) = exactTupleRank G A b ⊕ 1`, so
`SU(b, c / A) = RM(b, c / A) = RM(b / A) ⊕ 1`. -/
theorem lemma_3_12_of_c_mem_connClosure {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) {c : V}
    (hc : c ∈ connClosure G A) (hd : ordinalDist G c (A ∪ Set.range b) = 1) :
    exactTupleRank G A (Fin.snoc b c) = Ordinal.nadd (exactTupleRank G A b) 1 ∧
      HasSURank V ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
        (Ordinal.nadd (exactTupleRank G A b) 1) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
        (Ordinal.nadd (exactTupleRank G A b) 1) ∧
      ∀ α : Ordinal.{0},
        HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf b) α →
          HasTypeOrdMorleyRank V A
            ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
            (Ordinal.nadd α 1) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hM).1
  have hrank : exactTupleRank G A (Fin.snoc b c) = Ordinal.nadd (exactTupleRank G A b) 1 := by
    rw [exactTupleRank_snoc_of_mem_connClosure hG hA b hc, hd]
  have hbc := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ hA (Fin.snoc b c)
  have hb := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ hA b
  rw [hrank] at hbc
  refine ⟨hrank, hbc.1, hbc.2, fun α hα ↦ ?_⟩
  have hα_eq : α = exactTupleRank G A b := le_antisymm
    (not_lt.mp fun hgt ↦ (hasTypeOrdMorleyRank_iff.mp hb.2).2
      ((hasTypeOrdMorleyRank_iff.mp hα).1.anti_left (Order.add_one_le_of_lt hgt)))
    (not_lt.mp fun hgt ↦ (hasTypeOrdMorleyRank_iff.mp hα).2
      ((hasTypeOrdMorleyRank_iff.mp hb.2).1.anti_left (Order.add_one_le_of_lt hgt)))
  exact hα_eq ▸ hbc.2

/-- **Repaired Lemma 3.12 (tuple in connected closure)**: if every coordinate of `b` lies in
`connClosure G A` and `D(c / A ∪ range b) = 1` in a nonempty $\kappa$-type-saturated model
`V ⊨ T_infty` (`ℵ₀ ≤ κ`, `A` finite), then `RM(b, c / A) = RM(b / A) ⊕ 1`. -/
theorem lemma_3_12_of_mem_connClosure {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V) {c : V}
    (hb : ∀ i : Fin n, b i ∈ connClosure G A) (hd : ordinalDist G c (A ∪ Set.range b) = 1) :
    exactTupleRank G A (Fin.snoc b c) = Ordinal.nadd (exactTupleRank G A b) 1 ∧
      HasSURank V ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
        (Ordinal.nadd (exactTupleRank G A b) 1) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
        (Ordinal.nadd (exactTupleRank G A b) 1) ∧
      ∀ α : Ordinal.{0},
        HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf b) α →
          HasTypeOrdMorleyRank V A
            ((Language.graph[[A]].completeTheory V).typeOf (Fin.snoc b c))
            (Ordinal.nadd α 1) := by
  have hc : c ∈ connClosure G A := by
    have hlt : G.edistToSet c (convClosure G (A ∪ Set.range b)) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [ordinalDist_of_top htop] at hd
      exact ((by exact_mod_cast Ordinal.natCast_lt_omega0 1 : (1 : Ordinal.{0}) < ω)).ne' hd
    obtain ⟨x, hxA | ⟨i, rfl⟩, hcx⟩ :=
      mem_connClosure_iff.mp ((edistToSet_convClosure_lt_top_iff G (A ∪ Set.range b) c).mp hlt)
    · exact mem_connClosure_iff.mpr ⟨x, hxA, hcx⟩
    · exact connClosure_of_edist_lt_top hcx (hb i)
  exact lemma_3_12_of_c_mem_connClosure G hSg hM hSat hκ hA b hc hd

/-- **Repaired Theorem 3.13 (all coordinates in `connClosure G A`)**: in any nonempty
$\kappa$-type-saturated model `V ⊨ T_infty` (`ℵ₀ ≤ κ`), if `A` is finite and
`∀ i, b i ∈ connClosure G A`, then
`SU(b / A) = RM(b / A) = ⨁_{i < n} D(b_i / A b_{<i})`. -/
theorem thm_3_13_of_mem_connClosure {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V)
    (hb : ∀ i : Fin n, b i ∈ connClosure G A) :
    exactTupleRank G A b = tupleOrdinalDist G A b ∧
      HasSURank V ((Language.graph[[A]].completeTheory V).typeOf b) (tupleOrdinalDist G A b) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf b)
        (tupleOrdinalDist G A b) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have heq := exactTupleRank_eq_tupleOrdinalDist_of_distinct_nonConnComponents
    ((model_T_infty_iff G).mp hM).1 hA b fun i _ _ hi _ ↦ False.elim (hi (hb i))
  have hr := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ hA b
  rw [heq] at hr; exact ⟨heq, hr.1, hr.2⟩

/-- **Repaired Theorem 3.13 (distinct non-`connClosure` components)**: in any nonempty
$\kappa$-type-saturated model `V ⊨ T_infty` (`ℵ₀ ≤ κ`), if `A` is finite and distinct
coordinates outside `connClosure G A` lie in pairwise disconnected components, then
`SU(b / A) = RM(b / A) = ⨁_{i < n} D(b_i / A b_{<i})`. -/
theorem thm_3_13_of_distinct_nonConnComponents {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [Sg : Language.graph.Structure V] (hSg : G.structure = Sg)
    (hM : @Theory.Model Language.graph V Sg T_infty)
    {κ : Cardinal.{_}} (hSat : Language.graph.IsTypeSaturated V κ) (hκ : ℵ₀ ≤ κ)
    {A : Set V} (hA : A.Finite) {n : ℕ} (b : Fin n → V)
    (hdist : ∀ i j : Fin n, i ≠ j → b i ∉ connClosure G A → b j ∉ connClosure G A →
      G.edist (b i) (b j) = ⊤) :
    exactTupleRank G A b = tupleOrdinalDist G A b ∧
      HasSURank V ((Language.graph[[A]].completeTheory V).typeOf b) (tupleOrdinalDist G A b) ∧
      HasTypeOrdMorleyRank V A ((Language.graph[[A]].completeTheory V).typeOf b)
        (tupleOrdinalDist G A b) := by
  subst hSg; let _ : Language.graph.Structure V := G.structure
  have heq := exactTupleRank_eq_tupleOrdinalDist_of_distinct_nonConnComponents
    ((model_T_infty_iff G).mp hM).1 hA b hdist
  have hr := hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty G rfl hM hSat hκ hA b
  rw [heq] at hr; exact ⟨heq, hr.1, hr.2⟩

end Papers.arxiv_2309_00991
