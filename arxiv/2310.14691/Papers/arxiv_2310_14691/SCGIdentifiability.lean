module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14691.ESCGIdentifiability
public import Papers.arxiv_2310_14691.SCGPaths

/-!
# Identifiability of Total Effects in Summary Causal Graphs

Formalizes the main SCG sufficient identifiability results of Assaad, Devijver, Gaussier, Gössler,
and Meynaoui (`arXiv:2310.14691`, UAI 2024 camera-ready source
`Identification_Summary_UAI24_Camera_Ready.tex` and `supplement_Camera_Ready.tex`) under standard
Lean axioms.

## Main declarations

- Non-ancestor and single-cycle SCG lemmas: `scg_nonAncestor_notMem_descendantSet`,
  `scg_nonAncestor_interventional_eq`, `scg_nonAncestor_isDoFreeIdentifiable`,
  `scg_nonAncestor_isBackdoorOverCandidates`, `scg_lemma2_isBackdoorOverCandidates`,
  `scg_lemma2_identifiable`, `scg_lemma3_isBackdoorOverCandidates`, `scg_lemma3_identifiable`.
- Main SCG identifiability theorem: `IsSCGIdentifiableCond`, `IsSCGIdentifiableCondV2`,
  `isSCGIdentifiableCond_iff_v2`, `scg_adjustmentSetA_isBackdoorOverCandidates`,
  `scg_identifiable`, `scg_identifiable_v2`.
- Ancestor-restricted adjustment set: `scg_adjustmentSetA'_isBackdoor_of_adjustmentSetA`,
  `scg_adjustmentSetA'_isBackdoorOverCandidates`, `scg_adjustmentSetA'_sound`.
- Non-vacuity and non-identifiability helpers: `fig5aSCG`, `fig5bSCG`, `fig5cSCG`,
  `fig5a_identifiable`, `fig5b_identifiable`, `fig5c_identifiable`,
  `not_isDoFreeIdentifiable_of_equal_joint`, `not_isBackdoorOverCandidates_of_two_candidates`.

## Source correspondence

- `\label{sec:SCG}` (`Identification_Summary_UAI24_Camera_Ready.tex:369-515`): SCG sufficient
  conditions and adjustment sets.
- Lemma `\label{lemma:1}` (`474-478`, `supplement_Camera_Ready.tex:56-59`), Lemma `\label{lemma:2}`
  (`482-491`, `:62-72`), and Lemma `\label{lemma:3}` (`496-505`, `:76-100`).
- Theorem `\label{Thm:identification_summary}` & Version 2 (`388-401`,
  `supplement_Camera_Ready.tex:128-135`).
- Proposition 2 (`513-515`, `supplement_Camera_Ready.tex:110-123`) and Figure 5 (`figure5.tex`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2310_14691
open Function Relation ProbabilityTheory
universe u

/-! ### Section 1: Graph Path and Cycle Helpers -/
section GraphHelpers

private lemma exists_isDirectedPathFromTo_of_reflTransGen {V : Type*} {G : Digraph V} {a b : V}
    (h : ReflTransGen G.Adj a b) : ∃ P : List V, G.IsDirectedPathFromTo P a b := by
  classical induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], G.isDirectedPath_singleton b, rfl, rfl⟩
  | @head u c huc _ ih =>
    obtain ⟨P, hP⟩ := ih; by_cases hu : u ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨P.drop i, hP.1.drop hi, by rw [List.drop_eq_getElem_cons hi]; rfl,
        by rw [← List.getLast?_append_of_ne_nil (P.take i) (by simp; omega),
          List.take_append_drop]; exact hP.2.2⟩
    · refine ⟨u :: P, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hP.1.nodup⟩, ?_⟩, rfl,
        by rw [List.getLast?_cons_of_ne_nil hP.1.ne_nil]; exact hP.2.2⟩
      rcases P with _ | ⟨p₀, _⟩; · exact (hP.1.ne_nil rfl).elim
      obtain rfl : p₀ = c := by simpa using hP.2.1
      exact List.isChain_cons_cons.mpr ⟨huc, hP.1.isChain⟩

private lemma isDirectedPathFromTo_suffix_of_mem {V : Type*} {G : Digraph V} {P : List V}
    {u v w : V} (hP : G.IsDirectedPathFromTo P u v) (hw : w ∈ P) :
    ∃ Q : List V, G.IsDirectedPathFromTo Q w v ∧ Q ⊆ P ∧ (w ≠ u → u ∉ Q) := by
  classical obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  refine ⟨P.drop i, ⟨hP.1.drop hi, by rw [List.drop_eq_getElem_cons hi]; rfl,
      by rw [← List.getLast?_append_of_ne_nil (P.take i) (by simp; omega),
        List.take_append_drop]; exact hP.2.2⟩,
    fun _ hz ↦ List.mem_of_mem_drop hz, fun hne hmem ↦ ?_⟩
  have hu : P[0]'hP.1.length_pos = u := Option.some.inj
    (by simpa [List.head?_eq_some_head hP.1.ne_nil, List.head_eq_getElem] using hP.2.1)
  cases i with | zero => exact hne hu | succ k =>
    obtain ⟨j, _, hju⟩ := List.getElem_of_mem (hu ▸ hmem); rw [List.getElem_drop] at hju
    have := hP.1.nodup.getElem_inj_iff.mp hju; omega

private lemma reflTransGen_induce_of_isChain {V : Type*} {G : Digraph V} {S : Set V} :
    ∀ {L : List V} (hL : L ≠ []), L.IsChain G.Adj → (hLS : ∀ v ∈ L, v ∈ S) →
      ReflTransGen (G.induce S).Adj ⟨L.head hL, hLS _ (List.head_mem hL)⟩
        ⟨L.getLast hL, hLS _ (List.getLast_mem hL)⟩
  | [], hL, _, _ => (hL rfl).elim | [_], _, _, _ => .refl
  | u :: v :: r, _, hch, hLS => by
    simpa using ReflTransGen.head (a := ⟨u, hLS u List.mem_cons_self⟩)
      (b := ⟨v, hLS v (List.mem_cons_of_mem u List.mem_cons_self)⟩)
      (Digraph.induce_adj.mpr (List.isChain_cons_cons.mp hch).1)
      (reflTransGen_induce_of_isChain (List.cons_ne_nil v r)
        (List.isChain_cons_cons.mp hch).2 fun z hz ↦ hLS z (List.mem_cons_of_mem u hz))

private lemma exists_split_first_mem {α : Type*} (S : α → Prop) :
    ∀ (L : List α), (∃ z ∈ L, S z) → ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ (∀ u ∈ L₁, ¬ S u) ∧ S z
  | [], ⟨_, hm, _⟩ => (List.not_mem_nil hm).elim
  | a :: t, ⟨z, hz, hSz⟩ => by
    classical by_cases ha : S a
    · exact ⟨[], a, t, rfl, fun _ hm ↦ (List.not_mem_nil hm).elim, ha⟩
    · obtain ⟨L₁, z', L₂, rfl, hL₁, hSz'⟩ := exists_split_first_mem S t
        ⟨z, (List.mem_cons.mp hz).resolve_left (· ▸ ha |> (· hSz)), hSz⟩
      exact ⟨a :: L₁, z', L₂, rfl, fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ ha) (hL₁ u), hSz'⟩

private lemma exists_cycle_of_two_paths {V : Type*} {G : Digraph V} {y z : V} (hyz : y ≠ z)
    {P Q : List V} (hP : G.IsDirectedPathFromTo P y z) (hQ : G.IsDirectedPathFromTo Q z y) :
    ∃ C : List V, IsDirectedCycleThrough G y C ∧ ∃ w ∈ C, w ≠ y ∧ w ∈ P.tail := by
  classical rcases P with _ | ⟨p₀, Pt⟩; · exact (hP.1.ne_nil rfl).elim
  have hp₀ : p₀ = y := by simpa using hP.2.1
  rw [hp₀] at hP
  have hQsplit : Q.dropLast ++ [y] = Q := (by simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil]
    using hQ.2.2 : Q.getLast hQ.1.ne_nil = y) ▸ List.dropLast_append_getLast hQ.1.ne_nil
  obtain ⟨L₁, _, _, hPt, hL₁, hwM⟩ := exists_split_first_mem (· ∈ Q.dropLast) Pt
    ⟨z, (List.mem_cons.mp (List.mem_of_getLast? hP.2.2)).resolve_left hyz.symm, by
      have hzQ := List.mem_of_head? hQ.2.1; rw [← hQsplit] at hzQ; simpa [hyz.symm] using hzQ⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwM
  let Pseg := (y :: L₁) ++ [Q.dropLast[i]]; let M := Q.dropLast.drop i
  have hPseg : G.IsDirectedPathFromTo Pseg y Q.dropLast[i] := ⟨(by simp [Pseg, hPt,
      List.take_succ_cons, List.take_append] : Pseg = (y :: Pt).take (L₁.length + 2)) ▸
    hP.1.take (Nat.le_add_left 1 _), rfl, List.getLast?_concat⟩
  have hMcons : M = Q.dropLast[i] :: M.tail := by
    rw [show M = Q.dropLast.drop i from rfl, List.drop_eq_getElem_cons hi]; rfl
  have hMne : M ≠ [] := hMcons ▸ List.cons_ne_nil _ _
  have hiQ : i < Q.length := by have := List.length_dropLast (xs := Q); omega
  have hdrop_eq : Q.drop i = M ++ [y] := by
    have := List.drop_append_of_le_length hi.le (l₂ := [y]); rwa [hQsplit] at this
  have hM : G.IsDirectedPathFromTo M Q.dropLast[i] (M.getLast hMne) := ⟨(by simp [hdrop_eq] :
      (Q.drop i).take M.length = M) ▸ (hQ.1.drop hiQ).take (List.length_pos_iff.mpr hMne),
    by rw [hMcons]; rfl, List.getLast?_eq_some_getLast hMne⟩
  have hQnd : (Q.dropLast ++ [y]).Nodup := by rw [hQsplit]; exact hQ.1.nodup
  have hMy : y ∉ M := fun hy ↦ (List.nodup_append.mp hQnd).2.2 y
    (List.mem_of_mem_drop hy) y (List.mem_singleton_self y) rfl
  have hC := hPseg.append_tail hM fun u huP huM ↦ by
    simp only [Pseg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at huP
    rcases huP with (rfl | huL₁) | rfl
    exacts [hMy (List.mem_of_mem_tail huM), hL₁ u huL₁ (List.mem_of_mem_drop
      (List.mem_of_mem_tail huM)), (List.nodup_cons.mp (hMcons ▸ hM.1.nodup)).1 huM]
  refine ⟨Pseg ++ M.tail, isDirectedCycleThrough_iff.mpr ⟨⟨hC.1.ne_nil, hC.1.nodup, hC.1.isChain,
    ?_⟩, List.mem_of_head? hC.2.1⟩, Q.dropLast[i], List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _)),
    fun hwy ↦ hMy (by rw [← hwy, hMcons]; exact List.mem_cons_self), by simp [hPt]⟩
  rw [show (Pseg ++ M.tail).getLast hC.1.ne_nil = M.getLast hMne by
      simpa [List.getLast?_eq_some_getLast hC.1.ne_nil] using hC.2.2,
    show (Pseg ++ M.tail).head hC.1.ne_nil = y by
      simpa [List.head?_eq_some_head hC.1.ne_nil] using hC.2.1]
  exact (List.isChain_append.mp (hdrop_eq ▸ (hQ.1.drop hiQ).isChain)).2.2 _
    (List.getLast?_eq_some_getLast hMne) _ rfl

private lemma not_exists_backdoor_gt_two_of_no_cycles {V : Type*} {Gs : Digraph V} {x y : V}
    (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y)
    (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y) {πs : List V} (hbd : IsBackdoorPath Gs x y πs)
    (hdesc : ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) (hlen : 2 < πs.length) : False := by
  classical rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
  rcases hbd with ⟨⟨hnd, _, hlast, _⟩, u, l', rfl, hux⟩; rcases l' with _ | ⟨z, r⟩; · simp at hlen
  have hux_ne : u ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
  have huy_ne : u ≠ y := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    (h ▸ List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlast))
  obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen (mem_descSet_iff.mp
    (hdesc u (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z r)])))
  by_cases hyP : y ∈ P
  · obtain ⟨P', hP', _, hP'x⟩ := isDirectedPathFromTo_suffix_of_mem hP hyP
    obtain ⟨R, hR⟩ := exists_isDirectedPathFromTo_of_reflTransGen (mem_ancSet_iff.mp hxanc)
    have hR' : ∃ R' : List V, Gs.IsDirectedPathFromTo R' u y := by
      by_cases huR : u ∈ R
      · exact ⟨_, (isDirectedPathFromTo_suffix_of_mem hR huR).choose_spec.1⟩
      · rcases R with _ | ⟨r₀, rt⟩; · exact (hR.1.ne_nil rfl).elim
        exact ⟨u :: r₀ :: rt, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨huR, hR.1.nodup⟩,
          List.isChain_cons_cons.mpr ⟨(by simpa using hR.2.1 : r₀ = x) ▸ hux, hR.1.isChain⟩⟩,
          rfl, by simpa using hR.2.2⟩
    obtain ⟨C, hC, w, hwC, hwy, hwP'⟩ := exists_cycle_of_two_paths huy_ne.symm hP' hR'.choose_spec
    exact hnonpair (hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr (.inr ⟨C, hC, w, hwC,
      fun hwx ↦ hP'x hxy.symm (hwx ▸ List.mem_of_mem_tail hwP'), hwy⟩))
  · have hxu : ReflTransGen (Gs.induce {v | v ≠ y}).Adj ⟨x, hxy⟩ ⟨u, huy_ne⟩ := by
      convert reflTransGen_induce_of_isChain hP.1.ne_nil hP.1.isChain (S := {v | v ≠ y})
        (fun w hw hwy ↦ hyP (hwy ▸ hw)) using 2 <;>
        [exact (by simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1 :
          P.head hP.1.ne_nil = x).symm;
         exact (by simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2 :
          P.getLast hP.1.ne_nil = u).symm]
    exact hcyc (hasCycleGtThrough_iff_exists_ne_transGen.mpr ⟨⟨u, huy_ne⟩,
      fun h ↦ hux_ne (congrArg Subtype.val h), (ReflTransGen.cases_head hxu).elim
        (fun h ↦ (hux_ne (congrArg Subtype.val h).symm).elim) fun ⟨_, h1, h2⟩ ↦ .head' h1 h2,
      .single (Digraph.induce_adj.mpr hux)⟩)

private lemma isBidirected_of_adj_anc_no_nonpair {V : Type*} {Gs : Digraph V} {x y : V}
    (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y) (hyx : Gs.Adj y x)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y) : IsBidirected Gs x y := by
  refine isBidirected_iff.mpr ⟨hxy, ?_, hyx⟩
  obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen (mem_ancSet_iff.mp hxanc)
  rcases P with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, r'⟩⟩⟩
  · exact (hP.1.ne_nil rfl).elim
  · exact (hxy ((by simpa using hP.2.1 : p₀ = x).symm.trans (by simpa using hP.2.2))).elim
  · exact (by simpa using hP.2.1 : p₀ = x) ▸ (by simpa using hP.2.2 : p₁ = y) ▸
      (List.isChain_cons_cons.mp hP.1.isChain).1
  · exfalso; have hp0 : p₀ = x := by simpa using hP.2.1
    exact hnonpair (hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr
      (.inr ⟨p₀ :: p₁ :: p₂ :: r', isDirectedCycleThrough_iff.mpr
        ⟨⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, by
          rw [show (p₀ :: p₁ :: p₂ :: r').getLast hP.1.ne_nil = y by
              simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2,
            show (p₀ :: p₁ :: p₂ :: r').head hP.1.ne_nil = x from hp0]; exact hyx⟩,
          List.mem_of_getLast? hP.2.2⟩, p₁, List.mem_cons_of_mem p₀ List.mem_cons_self,
        fun h ↦ (List.nodup_cons.mp hP.1.nodup).1 (hp0 ▸ h ▸ List.mem_cons_self),
        fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hP.1.nodup).2).1
          (h ▸ List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hP.2.2))⟩))

private lemma isBackdoorOverCandidates_adjustmentSetA_of_no_ambig {V : Type*} [Fintype V]
    {Gs : Digraph V} {γmax : ℕ} {x y : V} {t : ℤ} {γ : ℕ}
    (hno : ∀ {Gf : FTCG V}, IsCandidateFTCGOfSCG Gs γmax Gf →
      ∀ w : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t),
        w.support.Nodup → w.IsActive (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) →
        IsAmbiguousPath x t γ w.support → False) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) := by
  rw [isBackdoorOverCandidates_iff]; intro Gf hGf
  refine ⟨disjoint_adjustmentSetA_descendantSet hGf, ?_⟩
  rintro ⟨a, ha, b, hb, w, hw⟩; rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  obtain ⟨w', hw'act, hw'nd, _⟩ := exists_nodup_isActive_signedWalk w hw
  by_cases hw'amb : IsAmbiguousPath x t γ w'.support
  · exact hno hGf w' hw'nd hw'act hw'amb
  · obtain ⟨_, _, _, _, hnot⟩ := property_one_non_ambiguous_blocked hGf w' hw'amb
    exact hnot hw'act

end GraphHelpers

/-! ### Section 2: Non-Ancestor Invariance -/
section LemmaOne

/-- Non-ancestor descendant invariance in every candidate FTCG (standard Lean axioms). -/
theorem scg_nonAncestor_notMem_descendantSet {V : Type*} {Gs : Digraph V} {γmax : ℕ}
    {x y : V} (hnanc : x ∉ ancSet Gs y) (t : ℤ) (γ : ℕ) :
    ∀ Gf : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf →
      (y, t) ∉ Gf.graph.descendantSet {(x, t - (γ : ℤ))} := by
  intro Gf hGf ⟨z, hz, hreach⟩; rw [isCandidateFTCGOfSCG_iff] at hGf; rcases hGf with ⟨_, rfl⟩
  rw [Set.mem_singleton_iff] at hz; subst hz
  exact hnanc (mem_ancSet_iff.mpr (Gf.descendant_proj hreach))

/-- If `x ∉ ancSet Gs y`, the interventional marginal of `y_t` under `do(x_{t-γ} = a₀)` equals its
observational marginal in every candidate FTCG, proven under standard Lean axioms. -/
theorem scg_nonAncestor_interventional_eq {V : Type*} {Gs : Digraph V} {γmax : ℕ} {x y : V}
    (hnanc : x ∉ ancSet Gs y) (t : ℤ) (γ : ℕ) (α : V → Type u) [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ)) (Gf : FTCG V)
    (hGf : IsCandidateFTCGOfSCG Gs γmax Gf)
    (K : ∀ s : S, (∀ w : (Gf.graph.induce ↑S).inNeighborSet s, α w.1.1.1) → α s.1.1 → ℝ)
    (hK : IsCondProbTableFamily (α := fun s : S ↦ α s.1.1) (Gf.graph.induce ↑S) K)
    (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S) :
    cylinderMarginal (interventionalJointDist (α := fun s : S ↦ α s.1.1)
          (Gf.graph.induce ↑S) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
      cylinderMarginal (bayesianJointDist (α := fun s : S ↦ α s.1.1) (Gf.graph.induce ↑S) K)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) :=
  interventional_eq_observational_of_forall_nonDescendant
    (scg_nonAncestor_notMem_descendantSet hnanc t γ) α a₀ b₀ S Gf hGf K hK hxS hyS

/-- Non-ancestor do-free identifiability over candidate FTCGs (standard Lean axioms). -/
theorem scg_nonAncestor_isDoFreeIdentifiable {V : Type*} {Gs : Digraph V} {γmax : ℕ}
    {x y : V} (hnanc : x ∉ ancSet Gs y) (t : ℤ) (γ : ℕ) :
    IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ :=
  nonDescendant_isDoFreeIdentifiable (scg_nonAncestor_notMem_descendantSet hnanc t γ)

/-- Non-ancestor backdoor validity of `adjustmentSetA` (standard Lean axioms). -/
theorem scg_nonAncestor_isBackdoorOverCandidates {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} (hnanc : x ∉ ancSet Gs y) (t : ℤ) (γ : ℕ) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) :=
  isBackdoorOverCandidates_adjustmentSetA_of_no_ambig fun hGf w' hw'nd hw'act hw'amb ↦
    hnanc (mem_ancSet_iff.mpr (mem_descSet_iff.mp
      ((active_ambiguous_walk_structure hGf w' hw'nd hw'act hw'amb).1.2 (y, t)
        w'.end_mem_support)))

end LemmaOne

/-! ### Section 3: Acyclic-Ancestral and Bidirected Lag-1 Exclusions -/
section LemmasTwoAndThree

/-- Acyclic-ancestral SCG backdoor criterion for `adjustmentSetA` (standard Lean axioms). -/
theorem scg_lemma2_isBackdoorOverCandidates {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} {t : ℤ} {γ : ℕ} (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y)
    (hcyc : γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnobd : ¬ ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) :=
  isBackdoorOverCandidates_adjustmentSetA_of_no_ambig fun hGf w' _ hw'act hw'amb ↦
    no_active_ambiguous_walk_of_lemma2 hGf hxy hxanc hcyc hnobd w' hw'act hw'amb

/-- Acyclic-ancestral SCG identifiability for `adjustmentSetA` (standard Lean axioms). -/
theorem scg_lemma2_identifiable {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {x y : V} {t : ℤ} {γ : ℕ} (hxy : x ≠ y) (hxanc : x ∈ ancSet Gs y)
    (hcyc : γ = 0 ∨ ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩)
    (hnobd : ¬ ∃ πs : List V, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) :
    IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA Gs γmax x t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ :=
  isValidAdjustmentSetOver_of_isBackdoorOverCandidates
    (scg_lemma2_isBackdoorOverCandidates hxy hxanc hcyc hnobd)
    (notMem_adjustmentSetA_self Gs γmax x t γ)

/-- Bidirected lag-`1` SCG backdoor criterion for `adjustmentSetA` (standard Lean axioms). -/
theorem scg_lemma3_isBackdoorOverCandidates {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} {t : ℤ} (hbid : IsBidirected Gs x y)
    (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, (isBidirected_iff.mp hbid).1⟩)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y)
    (huniq : ∀ πs : List V, IsBackdoorPath Gs x y πs → IsSigmaActiveEmpty Gs πs →
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) → πs = [x, y]) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t 1
      (adjustmentSetA Gs γmax x t 1 : Set (V × ℤ)) :=
  isBackdoorOverCandidates_adjustmentSetA_of_no_ambig fun hGf w' _ hw'act hw'amb ↦
    no_active_ambiguous_walk_of_lemma3 hGf hbid hcyc hnonpair huniq w' hw'act hw'amb

/-- Bidirected lag-`1` SCG identifiability for `adjustmentSetA` (standard Lean axioms). -/
theorem scg_lemma3_identifiable {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ}
    {x y : V} {t : ℤ} (hbid : IsBidirected Gs x y)
    (hcyc : ¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, (isBidirected_iff.mp hbid).1⟩)
    (hnonpair : ¬ HasCycleThroughNonPair Gs x y)
    (huniq : ∀ πs : List V, IsBackdoorPath Gs x y πs → IsSigmaActiveEmpty Gs πs →
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) → πs = [x, y]) :
    IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t 1
        (adjustmentSetA Gs γmax x t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t 1 :=
  isValidAdjustmentSetOver_of_isBackdoorOverCandidates
    (scg_lemma3_isBackdoorOverCandidates hbid hcyc hnonpair huniq)
    (notMem_adjustmentSetA_self Gs γmax x t 1)

end LemmasTwoAndThree

/-! ### Section 4: Main SCG Identifiability Conditions and Soundness -/
section MainTheorem

/-- Sufficient graphical condition for SCG identifiability of `P(y_t | do(x_{t-γ}))`. -/
def IsSCGIdentifiableCond {V : Type*} (Gs : Digraph V) {x y : V} (hxy : x ≠ y) (γ : ℕ) : Prop :=
  x ∉ ancSet Gs y ∨ (x ∈ ancSet Gs y ∧ ¬ ((γ ≠ 0 ∧ HasCycleGtThrough (Gs.induce {v | v ≠ y})
      ⟨x, hxy⟩) ∨ ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
    (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ (2 < πs.length ∨ (πs.length = 2 ∧ γ ≠ 1) ∨
      (πs.length = 2 ∧ γ = 1 ∧ HasCycleThroughNonPair Gs x y))))

/-- Definitional unfolding of `IsSCGIdentifiableCond`. -/
theorem isSCGIdentifiableCond_def {V : Type*} (Gs : Digraph V) {x y : V} (hxy : x ≠ y) (γ : ℕ) :
    IsSCGIdentifiableCond Gs hxy γ = (x ∉ ancSet Gs y ∨ (x ∈ ancSet Gs y ∧
      ¬ ((γ ≠ 0 ∧ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩) ∨ ∃ πs,
        IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ (2 < πs.length ∨ (πs.length = 2 ∧ γ ≠ 1) ∨
          (πs.length = 2 ∧ γ = 1 ∧ HasCycleThroughNonPair Gs x y))))) := by rfl

/-- Characterization of `IsSCGIdentifiableCond`. -/
@[simp, grind =] theorem isSCGIdentifiableCond_iff {V : Type*} {Gs : Digraph V} {x y : V}
    {hxy : x ≠ y} {γ : ℕ} : IsSCGIdentifiableCond Gs hxy γ ↔ x ∉ ancSet Gs y ∨
      (x ∈ ancSet Gs y ∧ ¬ ((γ ≠ 0 ∧ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩) ∨
        ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ (2 < πs.length ∨ (πs.length = 2 ∧ γ ≠ 1) ∨
        (πs.length = 2 ∧ γ = 1 ∧ HasCycleThroughNonPair Gs x y)))) := by rfl

/-- Equivalent disjunctive reformulation of the SCG identifiability condition. -/
def IsSCGIdentifiableCondV2 {V : Type*} (Gs : Digraph V) {x y : V} (hxy : x ≠ y) (γ : ℕ) : Prop :=
  x ∉ ancSet Gs y ∨ (x ∈ ancSet Gs y ∧ ((¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧
      ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨ (γ = 0 ∧ ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧
      IsSigmaActiveEmpty Gs πs ∧ ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨
    (¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧ (∃ πs, IsBackdoorPath Gs x y πs ∧
      IsSigmaActiveEmpty Gs πs ∧ (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ πs.length = 2) ∧
      γ = 1 ∧ ¬ HasCycleThroughNonPair Gs x y)))

/-- Definitional unfolding of `IsSCGIdentifiableCondV2`. -/
theorem isSCGIdentifiableCondV2_def {V : Type*} (Gs : Digraph V) {x y : V} (hxy : x ≠ y)
    (γ : ℕ) : IsSCGIdentifiableCondV2 Gs hxy γ = (x ∉ ancSet Gs y ∨ (x ∈ ancSet Gs y ∧
      ((¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧ ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧
          IsSigmaActiveEmpty Gs πs ∧ ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨
        (γ = 0 ∧ ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
          ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨
        (¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧ (∃ πs, IsBackdoorPath Gs x y πs ∧
          IsSigmaActiveEmpty Gs πs ∧ (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ πs.length = 2) ∧
          γ = 1 ∧ ¬ HasCycleThroughNonPair Gs x y)))) := by rfl

/-- Characterization of `IsSCGIdentifiableCondV2`. -/
@[simp, grind =] theorem isSCGIdentifiableCondV2_iff {V : Type*} {Gs : Digraph V} {x y : V}
    {hxy : x ≠ y} {γ : ℕ} : IsSCGIdentifiableCondV2 Gs hxy γ ↔ x ∉ ancSet Gs y ∨
      (x ∈ ancSet Gs y ∧ ((¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧
          ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨ (γ = 0 ∧ ¬ ∃ πs, IsBackdoorPath Gs x y πs ∧
          IsSigmaActiveEmpty Gs πs ∧ ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∨
        (¬ HasCycleGtThrough (Gs.induce {v | v ≠ y}) ⟨x, hxy⟩ ∧ (∃ πs, IsBackdoorPath Gs x y πs ∧
          IsSigmaActiveEmpty Gs πs ∧ (∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x) ∧ πs.length = 2) ∧
          γ = 1 ∧ ¬ HasCycleThroughNonPair Gs x y))) := by rfl

/-- Equivalence between `IsSCGIdentifiableCond` and `IsSCGIdentifiableCondV2`, proven under
standard Lean axioms. -/
theorem isSCGIdentifiableCond_iff_v2 {V : Type*} (Gs : Digraph V) {x y : V} (hxy : x ≠ y)
    (γ : ℕ) : IsSCGIdentifiableCond Gs hxy γ ↔ IsSCGIdentifiableCondV2 Gs hxy γ := by
  classical constructor
  · rintro (hnanc | ⟨hxanc, hcond⟩); · exact .inl hnanc
    refine .inr ⟨hxanc, ?_⟩; rw [not_or] at hcond; rcases hcond with ⟨h1, h2⟩
    by_cases hbd : ∃ πs, IsBackdoorPath Gs x y πs ∧ IsSigmaActiveEmpty Gs πs ∧
        ∀ v ∈ πs.tail.dropLast, v ∈ descSet Gs x
    · obtain ⟨πs, hbd, hsa, hdesc⟩ := hbd
      have hge : 2 ≤ πs.length := by obtain ⟨_, _, _, rfl, _⟩ := isBackdoorPath_iff.mp hbd; simp
      have hlen : πs.length = 2 := by
        have : ¬ 2 < πs.length := fun hgt ↦ h2 ⟨πs, hbd, hsa, hdesc, .inl hgt⟩; omega
      have hγ : γ = 1 := by by_contra hne; exact h2 ⟨πs, hbd, hsa, hdesc, .inr (.inl ⟨hlen, hne⟩)⟩
      exact .inr (.inr ⟨fun hcy ↦ h1 ⟨by omega, hcy⟩, ⟨πs, hbd, hsa, hdesc, hlen⟩, hγ,
        fun hnp ↦ h2 ⟨πs, hbd, hsa, hdesc, .inr (.inr ⟨hlen, hγ, hnp⟩)⟩⟩)
    · by_cases hγ0 : γ = 0; · exact .inr (.inl ⟨hγ0, hbd⟩)
      exact .inl ⟨fun hcy ↦ h1 ⟨hγ0, hcy⟩, hbd⟩
  · rintro (hnanc | ⟨hxanc, hdisj⟩); · exact .inl hnanc
    refine .inr ⟨hxanc, ?_⟩; rw [not_or]
    rcases hdisj with ⟨hnocyc, hnobd⟩ | ⟨rfl, hnobd⟩ | ⟨hnocyc, _, rfl, hnonpair⟩
    · exact ⟨fun h ↦ hnocyc h.2, fun ⟨πs, h1, h2, h3, _⟩ ↦ hnobd ⟨πs, h1, h2, h3⟩⟩
    · exact ⟨fun h ↦ h.1 rfl, fun ⟨πs, h1, h2, h3, _⟩ ↦ hnobd ⟨πs, h1, h2, h3⟩⟩
    · refine ⟨fun h ↦ hnocyc h.2, fun ⟨πs, hbd, _, hdesc, h⟩ ↦ ?_⟩
      rcases h with hgt | ⟨_, hne1⟩ | ⟨_, _, hnp⟩
      exacts [not_exists_backdoor_gt_two_of_no_cycles hxy hxanc hnocyc hnonpair hbd hdesc hgt,
        hne1 rfl, hnonpair hnp]

/-- Under `IsSCGIdentifiableCond Gs hxy γ`, `adjustmentSetA Gs γmax x t γ` satisfies the backdoor
criterion over all candidate FTCGs, proven under standard Lean axioms. -/
theorem scg_adjustmentSetA_isBackdoorOverCandidates {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} {hxy : x ≠ y} {t : ℤ} {γ : ℕ}
    (hcond : IsSCGIdentifiableCond Gs hxy γ) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) := by
  rcases (isSCGIdentifiableCond_iff_v2 Gs hxy γ).mp hcond with
    hnanc | ⟨hxanc, ⟨hnocyc, hnobd⟩ | ⟨rfl, hnobd⟩ | ⟨hnocyc, ⟨_, hbd₀, _, _, hlen₀⟩,
      rfl, hnonpair⟩⟩
  · exact scg_nonAncestor_isBackdoorOverCandidates hnanc t γ
  · exact scg_lemma2_isBackdoorOverCandidates hxy hxanc (.inr hnocyc) hnobd
  · exact scg_lemma2_isBackdoorOverCandidates hxy hxanc (.inl rfl) hnobd
  · rw [isBackdoorPath_iff, isVertexPath_iff] at hbd₀; rcases hbd₀ with ⟨hvp₀, u, l', rfl, hu⟩
    cases l' with | cons _ _ => simp at hlen₀ | nil =>
      rw [(by simpa using hvp₀.2.2.1 : u = y)] at hu
      refine scg_lemma3_isBackdoorOverCandidates
        (isBidirected_of_adj_anc_no_nonpair hxy hxanc hu hnonpair) hnocyc hnonpair ?_
      intro πs hbd _ hdesc
      have hle2 : πs.length ≤ 2 := not_lt.mp fun hgt ↦
        not_exists_backdoor_gt_two_of_no_cycles hxy hxanc hnocyc hnonpair hbd hdesc hgt
      rw [isBackdoorPath_iff, isVertexPath_iff] at hbd; rcases hbd with ⟨hvp, v, l'', rfl, _⟩
      cases l'' with | nil => rw [(by simpa using hvp.2.2.1 : v = y)] | cons _ _ => simp at hle2

/-- Main SCG identifiability theorem under `IsSCGIdentifiableCond` (standard Lean axioms). -/
theorem scg_identifiable {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ} {x y : V}
    {hxy : x ≠ y} {t : ℤ} {γ : ℕ} (hcond : IsSCGIdentifiableCond Gs hxy γ) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA Gs γmax x t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ :=
  have hbd := scg_adjustmentSetA_isBackdoorOverCandidates (γmax := γmax) (t := t) hcond
  ⟨hbd, isValidAdjustmentSetOver_of_isBackdoorOverCandidates hbd
    (notMem_adjustmentSetA_self Gs γmax x t γ)⟩

/-- Main SCG identifiability theorem under `IsSCGIdentifiableCondV2` (standard Lean axioms). -/
theorem scg_identifiable_v2 {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ} {x y : V}
    {hxy : x ≠ y} {t : ℤ} {γ : ℕ} (hcond : IsSCGIdentifiableCondV2 Gs hxy γ) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA Gs γmax x t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ :=
  scg_identifiable ((isSCGIdentifiableCond_iff_v2 Gs hxy γ).mpr hcond)

end MainTheorem

/-! ### Section 5: Ancestor-Restricted Adjustment Set -/
section PropositionTwo

private lemma anc_of_consFwd {U : Type*} {D : Digraph U} {Z A : Set U}
    (hZA : D.ancestorSet Z ⊆ A) (hA : D.IsAncestralSet A) :
    ∀ {u m v : U} (h₁ : D.Adj u m) (r : D.SignedWalk m v),
      (Digraph.SignedWalk.consFwd h₁ r).IsActive Z → v ∈ A → m ∈ A
  | _, _, _, _, .nil, _, hv => hv
  | _, _, _, _, .consFwd h₂ r, hw, hv => hA h₂ (anc_of_consFwd hZA hA h₂ r hw.2 hv)
  | _, _, _, _, .consBwd _ _, hw, _ => hZA hw.2.1

private lemma support_mem_ancestral {U : Type*} {D : Digraph U} {Z A : Set U}
    (hA : D.IsAncestralSet A) (hZA : D.ancestorSet Z ⊆ A) :
    ∀ {u v : U} (w : D.SignedWalk u v), w.IsActive Z → u ∈ A → v ∈ A → ∀ z ∈ w.support, z ∈ A
  | _, _, .nil, _, huA, _, z, hz => (List.mem_singleton.mp hz) ▸ huA
  | _, _, .consFwd _ .nil, _, huA, hvA, _, hz => by
    simp only [Digraph.SignedWalk.support_consFwd, Digraph.SignedWalk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl; exacts [huA, hvA]
  | _, _, .consFwd h₁ (.consFwd h₂ r), hw, huA, hvA, z, hz => (List.mem_cons.mp hz).elim (· ▸ huA)
      (support_mem_ancestral hA hZA (.consFwd h₂ r) hw.2
        (anc_of_consFwd hZA hA h₁ (.consFwd h₂ r) hw hvA) hvA z)
  | _, _, .consFwd _ (.consBwd h₂ r), hw, huA, hvA, z, hz => by
    have hmA : _ ∈ A := hZA hw.2.1
    simp only [Digraph.SignedWalk.support_consFwd, Digraph.SignedWalk.support_consBwd,
      List.mem_cons] at hz; rcases hz with rfl | rfl | hzr
    exacts [huA, hmA, support_mem_ancestral hA hZA r hw.2.2 (hA h₂ hmA) hvA z hzr]
  | _, _, .consBwd h₁ r, hw, huA, hvA, z, hz => (List.mem_cons.mp hz).elim (· ▸ huA)
      (support_mem_ancestral hA hZA r hw.2 (hA h₁ huA) hvA z)

private lemma isActive_of_subset_inter {U : Type*} {D : Digraph U} {Z' Z A : Set U}
    (hZ'Z : Z' ⊆ Z) (hZA : Z ∩ A ⊆ Z') :
    ∀ {u v : U} (w : D.SignedWalk u v), w.IsActive Z' → (∀ z ∈ w.support, z ∈ A) → w.IsActive Z
  | _, _, .nil, hw, hm => fun h ↦ hw (hZA ⟨h, hm _ List.mem_cons_self⟩)
  | _, _, .consFwd _ .nil, hw, hm => ⟨fun h ↦ hw.1 (hZA ⟨h, hm _ List.mem_cons_self⟩),
      fun h ↦ hw.2 (hZA ⟨h, hm _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)⟩
  | u, _, .consFwd _ (.consFwd h₂ r), hw, hm => ⟨fun h ↦ hw.1 (hZA ⟨h, hm _ List.mem_cons_self⟩),
      isActive_of_subset_inter hZ'Z hZA (.consFwd h₂ r) hw.2 fun z h ↦
        hm z (List.mem_cons_of_mem u h)⟩
  | u, _, .consFwd _ (.consBwd _ r), hw, hm => ⟨fun h ↦ hw.1 (hZA ⟨h, hm _ List.mem_cons_self⟩),
      D.ancestorSet_mono hZ'Z hw.2.1, isActive_of_subset_inter hZ'Z hZA r hw.2.2
        fun z hz ↦ hm z (List.mem_cons_of_mem u (List.mem_cons_of_mem _ hz))⟩
  | u, _, .consBwd _ r, hw, hm => ⟨fun h ↦ hw.1 (hZA ⟨h, hm _ List.mem_cons_self⟩),
      isActive_of_subset_inter hZ'Z hZA r hw.2 fun z h ↦ hm z (List.mem_cons_of_mem u h)⟩

/-- Whenever `adjustmentSetA` is a backdoor over candidate FTCGs, its ancestor restriction
`adjustmentSetA'` is as well (standard Lean axioms). -/
theorem scg_adjustmentSetA'_isBackdoor_of_adjustmentSetA {V : Type*} [Fintype V]
    {Gs : Digraph V} {γmax : ℕ} {x y : V} {t : ℤ} {γ : ℕ}
    (hbd : IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ))) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA' Gs γmax x y t γ : Set (V × ℤ)) := by
  rw [isBackdoorOverCandidates_iff] at hbd ⊢; intro Gf hGf; have hGf_bd := hbd Gf hGf
  have hsub : (adjustmentSetA' Gs γmax x y t γ : Set (V × ℤ)) ⊆
      (adjustmentSetA Gs γmax x t γ : Set (V × ℤ)) :=
    Finset.coe_subset.mpr (adjustmentSetA'_subset_adjustmentSetA Gs γmax x y t γ)
  refine ⟨hGf_bd.1.mono_left hsub, ?_⟩
  rintro ⟨a, ha, b, hb, w, hw⟩; rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  let A : Set (V × ℤ) := {p : V × ℤ | p.1 ∈ ancSet Gs x ∨ p.1 ∈ ancSet Gs y}
  have hA : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).IsAncestralSet A := fun p _ hpq hqA ↦ by
    obtain ⟨ℓ, hle, _, hadj⟩ := Gf.exists_lag_of_adj hpq.2
    have hGs : Gs.Adj p.1 _ :=
      (isCandidateFTCGOfSCG_iff.mp hGf).2 ▸ (derivedSCG_adj Gf p.1 _).mpr ⟨ℓ, hle, hadj⟩
    exact hqA.elim (fun h ↦ .inl (mem_ancSet_iff.mpr (.head hGs (mem_ancSet_iff.mp h))))
      fun h ↦ .inr (mem_ancSet_iff.mpr (.head hGs (mem_ancSet_iff.mp h)))
  have hZA : (Gf.graph.deleteOutEdges {(x, t - (γ : ℤ))}).ancestorSet
      (adjustmentSetA' Gs γmax x y t γ : Set (V × ℤ)) ⊆ A := fun _ ⟨z, hz, huz⟩ ↦
    hA.mem_of_reflTransGen huz (mem_adjustmentSetA'_iff.mp (Finset.mem_coe.mp hz)).2
  exact hGf_bd.2 ⟨(x, t - (γ : ℤ)), rfl, (y, t), rfl, w, isActive_of_subset_inter hsub
    (fun _ ⟨h1, h2⟩ ↦ Finset.mem_coe.mpr (mem_adjustmentSetA'_iff.mpr ⟨Finset.mem_coe.mp h1, h2⟩))
    w hw (support_mem_ancestral hA hZA w hw
      (.inl (mem_ancSet_iff.mpr .refl)) (.inr (mem_ancSet_iff.mpr .refl)))⟩

/-- Backdoor criterion for `adjustmentSetA'` under `IsSCGIdentifiableCond`
(standard Lean axioms). -/
theorem scg_adjustmentSetA'_isBackdoorOverCandidates {V : Type*} [Fintype V] {Gs : Digraph V}
    {γmax : ℕ} {x y : V} {hxy : x ≠ y} {t : ℤ} {γ : ℕ} (hcond : IsSCGIdentifiableCond Gs hxy γ) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ
      (adjustmentSetA' Gs γmax x y t γ : Set (V × ℤ)) :=
  scg_adjustmentSetA'_isBackdoor_of_adjustmentSetA
    (scg_adjustmentSetA_isBackdoorOverCandidates hcond)

/-- Soundness of `adjustmentSetA'` under `IsSCGIdentifiableCond` (standard Lean axioms). -/
theorem scg_adjustmentSetA'_sound {V : Type*} [Fintype V] {Gs : Digraph V} {γmax : ℕ} {x y : V}
    {hxy : x ≠ y} {t : ℤ} {γ : ℕ} (hcond : IsSCGIdentifiableCond Gs hxy γ) :
    IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ
        (adjustmentSetA' Gs γmax x y t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG Gs γmax) x y t γ :=
  isValidAdjustmentSetOver_of_isBackdoorOverCandidates
    (scg_adjustmentSetA'_isBackdoorOverCandidates hcond) fun h ↦ notMem_adjustmentSetA_self
    Gs γmax x t γ (adjustmentSetA'_subset_adjustmentSetA Gs γmax x y t γ h)

end PropositionTwo

/-! ### Section 6: Identifiable Four-Vertex SCG Non-Vacuity Witnesses -/
section FigureFiveWitnesses

private lemma head_reflTransGen_of_isChain {V : Type*} {D : Digraph V} :
    ∀ {L : List V} (hL : L ≠ []), L.IsChain D.Adj → ∀ {v : V}, v ∈ L →
      ReflTransGen D.Adj (L.head hL) v
  | [], hL, _, _, _ => (hL rfl).elim | _ :: _, _, _, _, List.Mem.head _ => .refl
  | _ :: b :: t, _, hch, _, List.Mem.tail _ hv => .head (List.isChain_cons_cons.mp hch).1
      (head_reflTransGen_of_isChain (List.cons_ne_nil b t) (List.isChain_cons_cons.mp hch).2 hv)

private lemma exists_candidateFTCGOfSCG {V : Type*} (Gs : Digraph V) (γmax : ℕ) (hγ : 1 ≤ γmax) :
    ∃ Gf : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf := by
  refine ⟨⟨⟨fun a b ↦ Gs.Adj a.1 b.1 ∧ b.2 = a.2 + 1⟩, γmax, fun _ hv ↦ ?_,
    by rintro _ _ _ _ ⟨_, h⟩; omega, by rintro _ _ _ _ ⟨_, h⟩; omega,
    fun _ _ _ _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩⟩, ?_⟩
  · suffices hlt : ∀ {a b : V × ℤ},
        TransGen (fun a b : V × ℤ ↦ Gs.Adj a.1 b.1 ∧ b.2 = a.2 + 1) a b → a.2 < b.2 from
      lt_irrefl _ (hlt hv)
    intro _ _ hab; induction hab with
    | single _ => omega | tail _ _ ih => exact ih.trans (by omega)
  · rw [isCandidateFTCGOfSCG_iff]; refine ⟨rfl, ?_⟩; ext u v; simp only [derivedSCG_adj]
    exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨1, hγ, h, by omega⟩⟩

/-- Four-vertex SCG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z`, `3 = W`) with all self-loops and
directed edges `0 → 1`, `0 ↔ 2`, `3 → 2`, `3 → 1`. -/
def fig5aSCG : Digraph (Fin 4) where
  Adj u v := u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)
/-- Definitional unfolding of `fig5aSCG`. -/
theorem fig5aSCG_def : fig5aSCG = ⟨fun u v : Fin 4 ↦ u = v ∨ (u = 0 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)⟩ := by rfl
/-- Adjacency characterization for `fig5aSCG`. -/
@[simp, grind =] theorem fig5aSCG_adj (u v : Fin 4) :
    fig5aSCG.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) := by rfl

/-- Four-vertex SCG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z`, `3 = W`) with all self-loops and
directed edges `0 → 1`, `3 → 1`, `2 ↔ 3`, `2 → 0`. -/
def fig5bSCG : Digraph (Fin 4) where
  Adj u v := u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
/-- Definitional unfolding of `fig5bSCG`. -/
theorem fig5bSCG_def : fig5bSCG = ⟨fun u v : Fin 4 ↦ u = v ∨ (u = 0 ∧ v = 1) ∨
    (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)⟩ := by rfl
/-- Adjacency characterization for `fig5bSCG`. -/
@[simp, grind =] theorem fig5bSCG_adj (u v : Fin 4) :
    fig5bSCG.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

/-- Four-vertex SCG on `Fin 4` (`0 = X`, `1 = Y`, `2 = Z`, `3 = W`) with self-loops on `0, 2, 3`
(no self-loop on `Y = 1`) and directed edges `0 ↔ 1`, `2 → 0`, `3 → 2`, `3 → 1`. -/
def fig5cSCG : Digraph (Fin 4) where
  Adj u v := (u = v ∧ u ≠ 1) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)
/-- Definitional unfolding of `fig5cSCG`. -/
theorem fig5cSCG_def : fig5cSCG = ⟨fun u v : Fin 4 ↦ (u = v ∧ u ≠ 1) ∨ (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)⟩ := by rfl
/-- Adjacency characterization for `fig5cSCG`. -/
@[simp, grind =] theorem fig5cSCG_adj (u v : Fin 4) :
    fig5cSCG.Adj u v ↔ (u = v ∧ u ≠ 1) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1) := by rfl

private lemma fig5_induce_stay {G : Digraph (Fin 4)}
    (hstep : ∀ a b : Fin 4, a = 0 → b ≠ 1 → G.Adj a b → b = 0) :
    ¬ HasCycleGtThrough (G.induce {v | v ≠ 1}) ⟨0, by decide⟩ := by
  rw [hasCycleGtThrough_iff_exists_ne_transGen]; rintro ⟨w, hne, h0w, _⟩
  have hstay : ∀ {a b : {v : Fin 4 // v ≠ 1}},
      TransGen (G.induce {v | v ≠ 1}).Adj a b → a.1 = 0 → b.1 = 0 := fun hab ↦ by
    induction hab with
    | @single b h => exact fun ha ↦ hstep _ b.1 ha b.2 (Digraph.induce_adj.mp h)
    | @tail b c _ h ih => exact fun ha ↦ hstep _ c.1 (ih ha) c.2 (Digraph.induce_adj.mp h)
  exact hne (Subtype.ext (hstay h0w rfl))

private lemma fig5_reach_01 {G : Digraph (Fin 4)}
    (hstep : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → G.Adj a b → b = 0 ∨ b = 1) {s w : Fin 4}
    (hs : s = 0 ∨ s = 1) (hsw : ReflTransGen G.Adj s w) : w = 0 ∨ w = 1 := by
  induction hsw with | refl => exact hs | tail _ hab ih => exact hstep _ _ ih hab

private lemma fig5_backdoor_eq_pair_of_step01 {G : Digraph (Fin 4)}
    (hstep : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → G.Adj a b → b = 0 ∨ b = 1)
    {πs : List (Fin 4)} (hbd : IsBackdoorPath G 0 1 πs)
    (hdesc : ∀ v ∈ πs.tail.dropLast, v ∈ descSet G 0) : πs = [0, 1] := by
  rw [isBackdoorPath_iff, isVertexPath_iff] at hbd; rcases hbd with ⟨hvp, u, l', rfl, _⟩
  cases l' with
  | nil => rw [(by simpa using hvp.2.2.1 : u = 1)]
  | cons _ _ =>
    rcases fig5_reach_01 hstep (.inl rfl) (mem_descSet_iff.mp (hdesc u (by simp))) with rfl | rfl
    · exact absurd (List.nodup_cons.mp hvp.1).1 (by simp)
    · exact absurd (List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hvp.2.2.1))
        (List.nodup_cons.mp (List.nodup_cons.mp hvp.1).2).1

/-- Non-vacuity witness on `fig5aSCG` (`γ = 0`, standard Lean axioms). -/
theorem fig5a_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 4), IsCandidateFTCGOfSCG fig5aSCG γmax Gf) ∧
      IsSCGIdentifiableCond fig5aSCG (x := (0 : Fin 4)) (y := 1) (by decide) 0 ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG fig5aSCG γmax) 0 1 t 0
        (adjustmentSetA fig5aSCG γmax 0 t 0) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG fig5aSCG γmax) 0 1 t 0 := by
  have hxanc : (0 : Fin 4) ∈ ancSet fig5aSCG 1 :=
    mem_ancSet_iff.mpr (.single (.inr (.inl ⟨rfl, rfl⟩)))
  have hnobd : ¬ ∃ πs, IsBackdoorPath fig5aSCG 0 1 πs ∧ IsSigmaActiveEmpty fig5aSCG πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet fig5aSCG 0 := by
    rintro ⟨πs, hbd, _, hdesc⟩; rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
    rcases hbd with ⟨hvp, u, l', rfl, hu0⟩
    obtain rfl : u = 2 := (by simp only [fig5aSCG_adj]; decide :
        ∀ u : Fin 4, u ≠ 0 → fig5aSCG.Adj u 0 → u = 2)
      u (fun h ↦ (List.nodup_cons.mp hvp.1).1 (h ▸ List.mem_cons_self)) hu0
    rcases l' with _ | ⟨v, r⟩; · exact absurd hvp.2.2.1 (by decide)
    obtain rfl : v = 3 := (by simp only [fig5aSCG_adj]; decide : ∀ v : Fin 4, v ≠ 0 → v ≠ 2 →
        (fig5aSCG.Adj 2 v ∨ fig5aSCG.Adj v 2) → v = 3) v
      (fun h ↦ (List.nodup_cons.mp hvp.1).1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hvp.1).2).1 (h ▸ List.mem_cons_self))
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hvp.2.2.2).2).1
    rcases r with _ | ⟨_, _⟩; · exact absurd hvp.2.2.1 (by decide)
    suffices hne3 : ∀ w ∈ descSet fig5aSCG (0 : Fin 4), w ≠ 3 from hne3 3 (hdesc 3 (by simp)) rfl
    intro w hw; rw [mem_descSet_iff] at hw; induction hw with
    | refl => decide
    | tail _ hab ih => exact (by simp only [fig5aSCG_adj]; decide :
        ∀ a b : Fin 4, a ≠ 3 → fig5aSCG.Adj a b → b ≠ 3) _ _ ih hab
  have hcond : IsSCGIdentifiableCond fig5aSCG (x := (0 : Fin 4)) (y := 1) (by decide) 0 :=
    .inr ⟨hxanc, not_or.mpr ⟨fun h ↦ h.1 rfl,
      fun ⟨πs, h1, h2, h3, _⟩ ↦ hnobd ⟨πs, h1, h2, h3⟩⟩⟩
  exact ⟨exists_candidateFTCGOfSCG fig5aSCG γmax, hcond, (scg_identifiable hcond).2⟩

/-- Non-vacuity witness on `fig5bSCG` (all `γ : ℕ`, standard Lean axioms). -/
theorem fig5b_identifiable (γmax : ℕ) (t : ℤ) (γ : ℕ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 4), IsCandidateFTCGOfSCG fig5bSCG γmax Gf) ∧
      IsSCGIdentifiableCond fig5bSCG (x := (0 : Fin 4)) (y := 1) (by decide) γ ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG fig5bSCG γmax) 0 1 t γ
        (adjustmentSetA fig5bSCG γmax 0 t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG fig5bSCG γmax) 0 1 t γ := by
  have hxanc : (0 : Fin 4) ∈ ancSet fig5bSCG 1 :=
    mem_ancSet_iff.mpr (.single (.inr (.inl ⟨rfl, rfl⟩)))
  have hcyc : ¬ HasCycleGtThrough (fig5bSCG.induce {v | v ≠ 1}) ⟨(0 : Fin 4), by decide⟩ :=
    fig5_induce_stay (by simp only [fig5bSCG_adj]; decide)
  have hnobd : ¬ ∃ πs, IsBackdoorPath fig5bSCG 0 1 πs ∧ IsSigmaActiveEmpty fig5bSCG πs ∧
      ∀ v ∈ πs.tail.dropLast, v ∈ descSet fig5bSCG 0 := by
    rintro ⟨πs, hbd, _, hdesc⟩
    obtain rfl := fig5_backdoor_eq_pair_of_step01 (by simp only [fig5bSCG_adj]; decide) hbd hdesc
    rcases (isBackdoorPath_iff.mp hbd).2 with ⟨u, _, hcons, hadj⟩
    exact absurd ((by simpa using hcons.symm : u = 1 ∧ _).1 ▸ hadj)
      (by simp only [fig5bSCG_adj]; decide)
  have hcond : IsSCGIdentifiableCond fig5bSCG (x := (0 : Fin 4)) (y := 1) (by decide) γ :=
    .inr ⟨hxanc, not_or.mpr ⟨fun h ↦ hcyc h.2,
      fun ⟨πs, h1, h2, h3, _⟩ ↦ hnobd ⟨πs, h1, h2, h3⟩⟩⟩
  exact ⟨exists_candidateFTCGOfSCG fig5bSCG γmax, hcond, (scg_identifiable hcond).2⟩

/-- Non-vacuity witness on `fig5cSCG` (`γ = 1`, standard Lean axioms). -/
theorem fig5c_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 4), IsCandidateFTCGOfSCG fig5cSCG γmax Gf) ∧
      IsSCGIdentifiableCond fig5cSCG (x := (0 : Fin 4)) (y := 1) (by decide) 1 ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG fig5cSCG γmax) 0 1 t 1
        (adjustmentSetA fig5cSCG γmax 0 t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG fig5cSCG γmax) 0 1 t 1 := by
  have hcyc : ¬ HasCycleGtThrough (fig5cSCG.induce {v | v ≠ 1}) ⟨(0 : Fin 4), by decide⟩ :=
    fig5_induce_stay (by simp only [fig5cSCG_adj]; decide)
  have hstep : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → fig5cSCG.Adj a b → b = 0 ∨ b = 1 := by
    simp only [fig5cSCG_adj]; decide
  have hnonpair : ¬ HasCycleThroughNonPair fig5cSCG 0 1 := by
    simp only [hasCycleThroughNonPair_iff_adj_self_or_exists_ne, isDirectedCycleThrough_iff]
    rintro (hyy | ⟨c, ⟨hc, h1c⟩, w, hwc, hw0, hw1⟩)
    · rw [fig5cSCG_adj] at hyy; exact absurd hyy (by decide)
    · obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem h1c; have hc' := hc.rotate i
      have hhead : (c.rotate i).head hc'.ne_nil = c[i] := Option.some.inj (by
        rw [← List.head?_eq_some_head hc'.ne_nil, List.rotate_eq_drop_append_take hi.le,
          List.drop_eq_getElem_cons hi]; rfl)
      exact (fig5_reach_01 hstep (.inr rfl) (hi1 ▸ hhead ▸ head_reflTransGen_of_isChain hc'.ne_nil
        hc'.isChain (List.mem_rotate.mpr hwc))).elim hw0 hw1
  have huniq : ∀ πs, IsBackdoorPath fig5cSCG 0 1 πs → IsSigmaActiveEmpty fig5cSCG πs →
      (∀ v ∈ πs.tail.dropLast, v ∈ descSet fig5cSCG 0) → πs = [0, 1] :=
    fun _ hbd _ hdesc ↦ fig5_backdoor_eq_pair_of_step01 hstep hbd hdesc
  have hcond : IsSCGIdentifiableCond fig5cSCG (x := (0 : Fin 4)) (y := 1) (by decide) 1 := by
    refine .inr ⟨mem_ancSet_iff.mpr (.single (.inr (.inl ⟨rfl, rfl⟩))),
      not_or.mpr ⟨fun h ↦ hcyc h.2, ?_⟩⟩
    rintro ⟨πs, hbd, hsa, hdesc, hgt | ⟨_, hne1⟩ | ⟨_, _, hnp⟩⟩
    exacts [by have := huniq πs hbd hsa hdesc; subst this; simp at hgt, hne1 rfl, hnonpair hnp]
  exact ⟨exists_candidateFTCGOfSCG fig5cSCG γmax, hcond, (scg_identifiable hcond).2⟩

end FigureFiveWitnesses

/-! ### Section 7: Two-Candidate Non-Identifiability Helpers -/
section NonIdentifiabilityHelpers

private lemma isActive_of_empty {U : Type*} {D : Digraph U} {Z : Set U} :
    ∀ {u v : U} (w : D.SignedWalk u v), w.IsActive ∅ → (∀ z ∈ w.support, z ∉ Z) → w.IsActive Z
  | _, _, .nil, _, hz => hz _ List.mem_cons_self
  | _, _, .consFwd _ .nil, _, hz =>
      ⟨hz _ List.mem_cons_self, hz _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | u, _, .consFwd _ (.consFwd h₂ r₂), hw, hz => ⟨hz _ List.mem_cons_self,
      isActive_of_empty (.consFwd h₂ r₂) hw.2 fun z h ↦ hz z (List.mem_cons_of_mem u h)⟩
  | _, _, .consFwd _ (.consBwd _ _), hw, _ => by simp at hw
  | u, _, .consBwd _ rest, hw, hz => ⟨hz _ List.mem_cons_self,
      isActive_of_empty rest hw.2 fun z h ↦ hz z (List.mem_cons_of_mem u h)⟩

/-- Two-candidate non-identifiability criterion: two candidate FTCGs admitting positive Boolean
CPT families on arbitrary large windows `S ⊇ R` with equal observational joints and distinct
interventional marginals refute `IsDoFreeIdentifiable.{0}`, proven under standard Lean axioms. -/
theorem not_isDoFreeIdentifiable_of_equal_joint {V : Type*} {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ} {Gf₁ Gf₂ : FTCG V} (hGf₁ : P_cand Gf₁) (hGf₂ : P_cand Gf₂)
    (hwit : ∀ R : Finset (V × ℤ), (x, t - (γ : ℤ)) ∈ R → (y, t) ∈ R →
      ∃ (a₀ b₀ : Bool) (S : Finset (V × ℤ)) (_ : R ⊆ S)
        (K₁ : ∀ s : S, (∀ _ : (Gf₁.graph.induce ↑S).inNeighborSet s, Bool) → Bool → ℝ)
        (K₂ : ∀ s : S, (∀ _ : (Gf₂.graph.induce ↑S).inNeighborSet s, Bool) → Bool → ℝ),
        IsCondProbTableFamily (α := fun _ : S ↦ Bool) (Gf₁.graph.induce ↑S) K₁ ∧
        IsCondProbTableFamily (α := fun _ : S ↦ Bool) (Gf₂.graph.induce ↑S) K₂ ∧
        (∀ ω, 0 < bayesianJointDist (α := fun _ : S ↦ Bool) (Gf₁.graph.induce ↑S) K₁ ω) ∧
        (∀ ω, 0 < bayesianJointDist (α := fun _ : S ↦ Bool) (Gf₂.graph.induce ↑S) K₂ ω) ∧
        bayesianJointDist (α := fun _ : S ↦ Bool) (Gf₁.graph.induce ↑S) K₁ =
          bayesianJointDist (α := fun _ : S ↦ Bool) (Gf₂.graph.induce ↑S) K₂ ∧
        ∀ (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S), cylinderMarginal
            (interventionalJointDist (α := fun _ : S ↦ Bool) (Gf₁.graph.induce ↑S) K₁
              ⟨(x, t - (γ : ℤ)), hxS⟩ a₀) {⟨(y, t), hyS⟩}
            (singletonConfig (α := fun _ : S ↦ Bool) ⟨(y, t), hyS⟩ b₀) ≠
          cylinderMarginal (interventionalJointDist (α := fun _ : S ↦ Bool) (Gf₂.graph.induce ↑S)
              K₂ ⟨(x, t - (γ : ℤ)), hxS⟩ a₀) {⟨(y, t), hyS⟩}
            (singletonConfig (α := fun _ : S ↦ Bool) ⟨(y, t), hyS⟩ b₀)) :
    ¬ IsDoFreeIdentifiable.{0} P_cand x y t γ := by
  rw [isDoFreeIdentifiable_def]; rintro ⟨R, hxR, hyR, hR⟩
  obtain ⟨a₀, b₀, S, hRS, K₁, K₂, hK₁, hK₂, hpos₁, hpos₂, heq, hne⟩ := hwit R hxR hyR
  obtain ⟨Φ, hΦ⟩ := hR (fun _ ↦ Bool) a₀ b₀ S hRS
  exact hne (hRS hxR) (hRS hyR) ((hΦ Gf₁ hGf₁ K₁ hK₁ hpos₁ (hRS hxR) (hRS hyR)).trans
    ((congrArg Φ heq).trans (hΦ Gf₂ hGf₂ K₂ hK₂ hpos₂ (hRS hxR) (hRS hyR)).symm))

/-- Two-candidate backdoor refutation via an `∅`-active walk whose support vertices are
descendants of `(x, t - γ)` in `Gf₁` or `Gf₂`, proven under standard Lean axioms. -/
theorem not_isBackdoorOverCandidates_of_two_candidates {V : Type*} {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ} {Z : Set (V × ℤ)} {Gf₁ Gf₂ : FTCG V}
    (hGf₁ : P_cand Gf₁) (hGf₂ : P_cand Gf₂)
    (w : (Gf₁.graph.deleteOutEdges {(x, t - (γ : ℤ))}).SignedWalk (x, t - (γ : ℤ)) (y, t))
    (hw : w.IsActive ∅) (hdesc : ∀ v ∈ w.support,
      v ∈ Gf₁.graph.descendantSet {(x, t - (γ : ℤ))} ∨
        v ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))}) :
    ¬ IsBackdoorOverCandidates P_cand x y t γ Z := by
  intro hbd; rw [isBackdoorOverCandidates_iff] at hbd
  have h1 := hbd Gf₁ hGf₁; have h2 := hbd Gf₂ hGf₂
  exact h1.2 ⟨(x, t - (γ : ℤ)), rfl, (y, t), rfl, w, isActive_of_empty w hw fun v hv hvZ ↦
    (hdesc v hv).elim (fun hd ↦ h1.1.le_bot ⟨hvZ, hd⟩) (fun hd ↦ h2.1.le_bot ⟨hvZ, hd⟩)⟩

end NonIdentifiabilityHelpers
end Papers.arxiv_2310_14691
