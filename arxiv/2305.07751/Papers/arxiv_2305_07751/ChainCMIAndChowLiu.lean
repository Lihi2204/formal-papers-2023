module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.EntropyAndPrivacy
public import Papers.arxiv_2305_07751.PrivateMutualInfoEstimator

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Conditional Mutual Information Identities and Chow–Liu Decomposition for Chains and Stars

Foundational information-theoretic identities and graphical-model separation lemmas supporting
Sections 5.3–5.4 and Appendices C–D of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina,
and Syed (*Private and Communication-Efficient Algorithms for Entropy Estimation*,
`arXiv:2305.07751v1`).

## Main declarations

- `Papers.arxiv_2305_07751.condMutualInfoRVReal_sub_eq_mutualInfoRV_sub`:
  $I(U; V \mid W) - I(U; W \mid V) = I(U; V) - I(U; W)$.
- `Papers.arxiv_2305_07751.IsTreeStructured.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath`:
  path-separation identity $I(X_a; X_c \mid X_b) = 0$ and
  $I(X_a; X_b \mid X_c) = I(X_a; X_b) - I(X_a; X_c) \ge 0$ when $b$ lies on the unique path
  between $a$ and $c$.
- `Papers.arxiv_2305_07751.IsChainGraph.mem_uniquePath_of_lt`,
  `Papers.arxiv_2305_07751.IsChainGraph.condMutualInfo_chain_triple`:
  Verma–Pearl conditional mutual information separation for ordered triples on a chain graph.
- `Papers.arxiv_2305_07751.IsStarGraph.mem_uniquePath_of_ne`,
  `Papers.arxiv_2305_07751.IsStarGraph.mutualInfo_center_sub_leaf`:
  center-versus-leaf mutual information separation on a star graph.
- `Papers.arxiv_2305_07751.IsTreeStructured.shannonEntropy_eq_sum_sub_sum_mutualInfo`:
  general Chow–Liu entropy decomposition without strict positivity.

## Source correspondence

- Appendix C, Lemma `\ref{lemma:condint_treedecomp_succ}` and the
  chain-triple identity:
  `condMutualInfoRVReal_sub_eq_mutualInfoRV_sub`,
  `IsTreeStructured.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath`,
  `IsChainGraph.condMutualInfo_chain_triple`.
- Appendix D, star-center mutual information comparison:
  `IsStarGraph.mutualInfo_center_sub_leaf`.
- Section 5.2, Eq. `\eqref{eq:clmain}`:
  `IsTreeStructured.shannonEntropy_eq_sum_sub_sum_mutualInfo`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Conditional Mutual Information Identities and General Chow–Liu Decomposition -/

section ChainCMIAndChowLiu

variable {Ω X Y Z : Type*}

private def tripleSwapEquiv (X Y Z : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] : (X × Y) × Z ≃ᵐ (X × Z) × Y :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma real_cmi_diff_alg (c1 c2 m1 m2 a b c ab ac bc abc : ℝ)
    (h1 : c1 = ac + bc - abc - c) (h2 : c2 = ab + bc - abc - b)
    (hm1 : m1 = a + b - ab) (hm2 : m2 = a + c - ac) :
    c1 - c2 = m1 - m2 := by
  subst c1 c2 m1 m2; ring

/-- Conditional mutual information difference identity:
$I(U; V \mid W) - I(U; W \mid V) = I(U; V) - I(U; W)$ for discrete random variables $U, V, W$. -/
theorem condMutualInfoRVReal_sub_eq_mutualInfoRV_sub [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P - condMutualInfoRVReal U W V P =
      (mutualInfoRV U V P).toReal - (mutualInfoRV U W P).toReal := by
  have h1 := condMutualInfoRVReal_eq_joint hU hV hW
  have h2 := condMutualInfoRVReal_eq_joint hU hW hV
  have hm1 := toReal_mutualInfoRV_eq_add_sub_joint hU hV
  have hm2 := toReal_mutualInfoRV_eq_add_sub_joint hU hW
  have hfnWV : (fun ω ↦ (W ω, V ω)) = MeasurableEquiv.prodComm ∘ (fun ω ↦ (V ω, W ω)) := by
    funext ω; rfl
  have hWV : shannonEntropyRVReal (fun ω ↦ (W ω, V ω)) P =
      shannonEntropyRVReal (fun ω ↦ (V ω, W ω)) P := by
    rw [hfnWV]
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hV.prodMk hW)
  have hfnUVW : (fun ω ↦ ((U ω, W ω), V ω)) =
      (tripleSwapEquiv X Y Z) ∘ (fun ω ↦ ((U ω, V ω), W ω)) := by
    funext ω; rfl
  have hUVW : shannonEntropyRVReal (fun ω ↦ ((U ω, W ω), V ω)) P =
      shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P := by
    rw [hfnUVW]
    exact shannonEntropyRVReal_comp_equiv (tripleSwapEquiv X Y Z) ((hU.prodMk hV).prodMk hW)
  exact real_cmi_diff_alg
    (condMutualInfoRVReal U V W P) (condMutualInfoRVReal U W V P)
    (mutualInfoRV U V P).toReal (mutualInfoRV U W P).toReal
    (shannonEntropyRVReal U P) (shannonEntropyRVReal V P) (shannonEntropyRVReal W P)
    (shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P)
    (shannonEntropyRVReal (fun ω ↦ (U ω, W ω)) P)
    (shannonEntropyRVReal (fun ω ↦ (V ω, W ω)) P)
    (shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P)
    h1 (by rw [h2, hWV, hUVW]) hm1 hm2

/-- Path-separation CMI identity on trees: if `p` is tree-structured on `T` and `b` lies on
`(hT.uniquePath a c).support`, then $I(X_a; X_c \mid X_b) = 0$ and
$I(X_a; X_b \mid X_c) = I(X_a; X_b) - I(X_a; X_c) \ge 0$. -/
theorem IsTreeStructured.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) {a b c : Fin d}
    (hb : b ∈ (hT.uniquePath a c).support) :
    condMutualInfoRVReal (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x c)
      (fun x : Fin d → α ↦ x b) hTS.1.toPMF.toMeasure = 0 ∧
    condMutualInfoRVReal (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x b)
      (fun x : Fin d → α ↦ x c) hTS.1.toPMF.toMeasure =
      (mutualInfoRV (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x b)
        hTS.1.toPMF.toMeasure).toReal -
      (mutualInfoRV (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x c)
        hTS.1.toPMF.toMeasure).toReal ∧
    0 ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x b)
      (fun x : Fin d → α ↦ x c) hTS.1.toPMF.toMeasure := by
  let P := hTS.1.toPMF.toMeasure
  have h0 : condMutualInfoRVReal (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x c)
      (fun x : Fin d → α ↦ x b) P = 0 :=
    hTS.condMutualInfo_eq_zero_of_mem_uniquePath hb
  have hdiff := condMutualInfoRVReal_sub_eq_mutualInfoRV_sub
    (U := fun x : Fin d → α ↦ x a) (V := fun x : Fin d → α ↦ x b)
    (W := fun x : Fin d → α ↦ x c) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hnn : 0 ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x a) (fun x : Fin d → α ↦ x b)
      (fun x : Fin d → α ↦ x c) P :=
    condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  refine ⟨h0, ?_, hnn⟩
  linarith

private def pathGraphWalkNat (d a b : ℕ) (hab : a ≤ b) (hb : b < d) :
    (SimpleGraph.pathGraph d).Walk ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨b, hb⟩ :=
  if h : a = b then
    Walk.nil.copy rfl (by subst h; rfl)
  else
    have hadj : (SimpleGraph.pathGraph d).Adj
        ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨a + 1, by omega⟩ := by
      rw [pathGraph_adj]; left; simp
    Walk.cons hadj (pathGraphWalkNat d (a + 1) b (by omega) hb)
termination_by b - a

private lemma mem_pathGraphWalkNat_support (d a k b : ℕ) (hak : a ≤ k) (hkb : k ≤ b) (hb : b < d) :
    (⟨k, Nat.lt_of_le_of_lt hkb hb⟩ : Fin d) ∈
      (pathGraphWalkNat d a b (hak.trans hkb) hb).support := by
  unfold pathGraphWalkNat
  split_ifs with h
  · have hka : k = a := by omega
    subst hka
    simp
  · rw [Walk.support_cons, List.mem_cons]
    rcases eq_or_lt_of_le hak with rfl | hak'
    · exact Or.inl rfl
    · exact Or.inr (mem_pathGraphWalkNat_support d (a + 1) k b hak' hkb hb)
termination_by b - a

private lemma mem_pathGraphWalkNat_support_ge (d a b : ℕ) (hab : a ≤ b) (hb : b < d)
    (v : Fin d) (hv : v ∈ (pathGraphWalkNat d a b hab hb).support) : a ≤ v.1 := by
  unfold pathGraphWalkNat at hv
  split_ifs at hv with h
  · subst h
    simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact le_rfl
  · rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact le_rfl
    · exact Nat.le_of_succ_le (mem_pathGraphWalkNat_support_ge d (a + 1) b (by omega) hb v hv)
termination_by b - a

private lemma pathGraphWalkNat_isPath (d a b : ℕ) (hab : a ≤ b) (hb : b < d) :
    (pathGraphWalkNat d a b hab hb).IsPath := by
  rw [Walk.isPath_def]
  unfold pathGraphWalkNat
  split_ifs with h
  · simp
  · rw [Walk.support_cons, List.nodup_cons]
    have htl : (pathGraphWalkNat d (a + 1) b (by omega) hb).support.Nodup :=
      (Walk.isPath_def _).mp (pathGraphWalkNat_isPath d (a + 1) b (by omega) hb)
    refine ⟨fun hmem ↦ ?_, htl⟩
    have hge := mem_pathGraphWalkNat_support_ge d (a + 1) b (by omega) hb ⟨a, by omega⟩ hmem
    dsimp only at hge
    omega
termination_by b - a

/-- In any chain graph `T` with path isomorphism `e : T ≃g SimpleGraph.pathGraph d`, if `e u < e w`
and `e w < e z`, then `w` lies on `(hT.uniquePath u z).support`. -/
theorem IsChainGraph.mem_uniquePath_of_lt {d : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (e : T ≃g SimpleGraph.pathGraph d) {u w z : Fin d} (huw : e u < e w) (hwz : e w < e z) :
    w ∈ (hT.uniquePath u z).support := by
  have huw' : (e u : ℕ) ≤ (e w : ℕ) := le_of_lt huw
  have hwz' : (e w : ℕ) ≤ (e z : ℕ) := le_of_lt hwz
  let q : (SimpleGraph.pathGraph d).Walk (e u) (e z) :=
    pathGraphWalkNat d (e u).1 (e z).1 (huw'.trans hwz') (e z).isLt
  have hq_path : q.IsPath := pathGraphWalkNat_isPath d (e u).1 (e z).1 (huw'.trans hwz') (e z).isLt
  let qT : T.Walk u z :=
    (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply z)
  have hqT_path : qT.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
    exact hq_path.support_nodup.map e.symm.injective
  have hmem : (e w) ∈ q.support :=
    mem_pathGraphWalkNat_support d (e u).1 (e w).1 (e z).1 huw' hwz' (e z).isLt
  rw [← hT.uniquePath_eq_of_isPath hqT_path]
  simp only [qT, Walk.support_copy, Walk.support_map, List.mem_map]
  exact ⟨e w, hmem, e.symm_apply_apply w⟩

/-- **Chain conditional mutual information separation**: if `p` is tree-structured on a chain
graph `T` (`e : T ≃g SimpleGraph.pathGraph d`) and every triple of distinct coordinates satisfies
$|I(X_i; X_j) - I(X_j; X_k)| \ge \varepsilon$, then for any three vertices in chain order
$v_r \prec v_s \prec v_t$ (`e vr < e vs < e vt`),
$I(X_{v_r}; X_{v_t} \mid X_{v_s}) = 0$, $I(X_{v_r}; X_{v_s} \mid X_{v_t}) \ge \varepsilon$, and
$I(X_{v_s}; X_{v_t} \mid X_{v_r}) \ge \varepsilon$. -/
theorem IsChainGraph.condMutualInfo_chain_triple {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) (e : T ≃g SimpleGraph.pathGraph d) {ε : ℝ}
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i) (fun x : Fin d → α ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j) (fun x : Fin d → α ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    {vr vs vt : Fin d} (hrs : e vr < e vs) (hst : e vs < e vt) :
    condMutualInfoRVReal (fun x : Fin d → α ↦ x vr) (fun x : Fin d → α ↦ x vt)
      (fun x : Fin d → α ↦ x vs) hTS.1.toPMF.toMeasure = 0 ∧
    ε ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x vr) (fun x : Fin d → α ↦ x vs)
      (fun x : Fin d → α ↦ x vt) hTS.1.toPMF.toMeasure ∧
    ε ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x vs) (fun x : Fin d → α ↦ x vt)
      (fun x : Fin d → α ↦ x vr) hTS.1.toPMF.toMeasure := by
  let P := hTS.1.toPMF.toMeasure
  have hrs_ne : vr ≠ vs := fun h ↦ absurd (congrArg e h) (ne_of_lt hrs)
  have hst_ne : vs ≠ vt := fun h ↦ absurd (congrArg e h) (ne_of_lt hst)
  have hrt_ne : vr ≠ vt := fun h ↦ absurd (congrArg e h) (ne_of_lt (hrs.trans hst))
  have hmem_fwd : vs ∈ (hT.uniquePath vr vt).support :=
    IsChainGraph.mem_uniquePath_of_lt hT e hrs hst
  have hmem_rev : vs ∈ (hT.uniquePath vt vr).support := by
    rw [← hT.uniquePath_reverse vr vt, Walk.support_reverse, List.mem_reverse]
    exact hmem_fwd
  obtain ⟨h0, h_fwd, hnn_fwd⟩ := hTS.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath hmem_fwd
  obtain ⟨_, h_rev, hnn_rev⟩ := hTS.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath hmem_rev
  have hm_fwd : ε ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x vr)
      (fun x : Fin d → α ↦ x vs) (fun x : Fin d → α ↦ x vt) P := by
    have hcomm : (mutualInfoRV (fun x : Fin d → α ↦ x vr) (fun x : Fin d → α ↦ x vs) P).toReal =
        (mutualInfoRV (fun x : Fin d → α ↦ x vs) (fun x : Fin d → α ↦ x vr) P).toReal := by
      rw [mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hm := hMargin vs vr vt hrs_ne.symm hrt_ne hst_ne
    rw [← hcomm, ← h_fwd, abs_of_nonneg (h_fwd ▸ hnn_fwd)] at hm
    exact hm
  have hm_rev : ε ≤ condMutualInfoRVReal (fun x : Fin d → α ↦ x vs)
      (fun x : Fin d → α ↦ x vt) (fun x : Fin d → α ↦ x vr) P := by
    have hccomm : condMutualInfoRVReal (fun x : Fin d → α ↦ x vs)
        (fun x : Fin d → α ↦ x vt) (fun x : Fin d → α ↦ x vr) P =
        condMutualInfoRVReal (fun x : Fin d → α ↦ x vt)
        (fun x : Fin d → α ↦ x vs) (fun x : Fin d → α ↦ x vr) P :=
      condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hcomm : (mutualInfoRV (fun x : Fin d → α ↦ x vt) (fun x : Fin d → α ↦ x vs) P).toReal =
        (mutualInfoRV (fun x : Fin d → α ↦ x vs) (fun x : Fin d → α ↦ x vt) P).toReal := by
      rw [mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hm := hMargin vs vt vr hst_ne hrt_ne.symm hrs_ne.symm
    rw [← hcomm, ← h_rev, abs_of_nonneg (h_rev ▸ hnn_rev), ← hccomm] at hm
    exact hm
  exact ⟨h0, hm_fwd, hm_rev⟩

/-- On any star graph `T` centered at `cStar`, `cStar` lies on the unique path between any two
distinct leaves `u ≠ cStar` and `v ≠ cStar`. -/
theorem IsStarGraph.mem_uniquePath_of_ne {d : ℕ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {u v : Fin d}
    (hu : u ≠ cStar) (hv : v ≠ cStar) (huv : u ≠ v) :
    cStar ∈ (hStar.isTree.uniquePath u v).support := by
  have hadj1 : T.Adj u cStar := (hStar u cStar).mpr (Or.inr ⟨rfl, hu⟩)
  have hadj2 : T.Adj cStar v := (hStar cStar v).mpr (Or.inl ⟨rfl, hv⟩)
  let q : T.Walk u v := Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hu, huv⟩, hv.symm, False.elim⟩
  rw [← hStar.isTree.uniquePath_eq_of_isPath hq_path]
  simp [q]

/-- **Star-graph center-versus-leaf MI separation**: if `p` is tree-structured on a star graph `T`
centered at `cStar` (`hStar : IsStarGraph T cStar`), then for any two distinct leaves
`u ≠ cStar` and `v ≠ cStar`, $I(X_u; X_v) \le I(X_{c^*}; X_u)$, and under the MI-difference
margin $|I(X_i; X_j) - I(X_j; X_k)| \ge \varepsilon$,
$I(X_{c^*}; X_u) - I(X_u; X_v) \ge \varepsilon$. -/
theorem IsStarGraph.mutualInfo_center_sub_leaf {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root) {u v : Fin d}
    (hu : u ≠ cStar) (hv : v ≠ cStar) (huv : u ≠ v) :
    (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v)
        hTS.1.toPMF.toMeasure).toReal ≤
      (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x u)
        hTS.1.toPMF.toMeasure).toReal ∧
    (∀ ε : ℝ, (∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i) (fun x : Fin d → α ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j) (fun x : Fin d → α ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ ε) →
      ε ≤ (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x u)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v)
          hTS.1.toPMF.toMeasure).toReal) := by
  let P := hTS.1.toPMF.toMeasure
  have hmem := hStar.mem_uniquePath_of_ne hu hv huv
  obtain ⟨_, hsub, hnn⟩ := hTS.condMutualInfo_eq_mutualInfo_sub_of_mem_uniquePath hmem
  have hcomm : (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x cStar) P).toReal =
      (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x u) P).toReal :=
    congrArg ENNReal.toReal
      (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
  have hle : (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v) P).toReal ≤
      (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x u) P).toReal := by
    linarith
  refine ⟨hle, fun ε hMargin ↦ ?_⟩
  have hm := hMargin cStar u v hu.symm huv hv.symm
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hm
  exact hm

private lemma separates_sdiff_treeParent {d : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) {v : Fin d} (hv : v ≠ root) {S : Set (Fin d)}
    (hS : S ⊆ (hT.sector root v)ᶜ) :
    T.SetSeparates {v} (S \ {hT.treeParent root v}) {hT.treeParent root v} := by
  rw [SimpleGraph.setSeparates_iff]
  rintro a ha b ⟨hbS, _⟩ q
  rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨dart, hdart, hfst, hsnd⟩ :=
    q.exists_boundary_dart (hT.sector root a) (hT.self_mem_sector root a) (hS hbS)
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp dart.adj with hchild | hpar
  · exact (hsnd (hT.isAncestor_trans hfst hchild.isAncestor)).elim
  · by_cases hfv : dart.fst = a
    · exact ⟨dart.snd, q.dart_snd_mem_support_of_mem_darts hdart,
        (hT.isAncestor_treeParent_of_isChild (hfv ▸ hpar)).symm⟩
    · have hfst_ne_root : dart.fst ≠ root := fun h ↦ hv (hT.isAncestor_root_iff.mp (h ▸ hfst))
      exact (hsnd ((hT.isAncestor_treeParent_of_isChild hpar) ▸
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hfst_ne_root).mp hfst).resolve_left
          (Ne.symm hfv))).elim

private lemma condMutualInfoRVReal_eq_zero_of_configCondIndep {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) {v : Fin d} (B C : Finset (Fin d))
    (hdisj : Disjoint ({v} : Set (Fin d)) (B : Set (Fin d))) (hvC : v ∉ C) (hBC : Disjoint B C)
    (hCI : configCondIndep hp {v} (B : Set (Fin d)) (C : Set (Fin d))) :
    condMutualInfoRVReal (fun x : Fin d → α ↦ x v)
      (fun x : Fin d → α ↦ fun w : (B : Set (Fin d)) ↦ x w.1)
      (fun x : Fin d → α ↦ fun w : (C : Set (Fin d)) ↦ x w.1) hp.toPMF.toMeasure = 0 := by
  classical
  have _ : Nonempty α := ⟨hp.nonempty.some v⟩
  have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hp hdisj).mp hCI
  let fV : (Fin d → α) → α := fun x ↦ x v
  let fB : (Fin d → α) → (↥(B : Set (Fin d)) → α) := fun x w ↦ x (w : Fin d)
  let fC : (Fin d → α) → (↥(C : Set (Fin d)) → α) := fun x w ↦ x (w : Fin d)
  change condMutualInfoRVReal fV fB fC hp.toPMF.toMeasure = 0
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro a b c
  let x₀ : Fin d → α := fun u ↦
    if huB : u ∈ B then b ⟨u, huB⟩ else if huC : u ∈ C then c ⟨u, huC⟩ else a
  have hx₀_v : x₀ v = a := by
    have hvB : v ∉ B := Set.disjoint_singleton_left.mp hdisj
    simp [x₀, hvB, hvC]
  have hx₀_B : ∀ u (hu : u ∈ B), x₀ u = b ⟨u, hu⟩ := fun u hu ↦ by simp [x₀, hu]
  have hx₀_C : ∀ u (hu : u ∈ C), x₀ u = c ⟨u, hu⟩ := fun u hu ↦ by
    have huB : u ∉ B := Finset.disjoint_right.mp hBC hu
    simp [x₀, huB, hu]
  have hp_eq : ∀ S : Set (Fin d),
      hp.toPMF.toMeasure.real {x : Fin d → α | ∀ u ∈ S, x u = x₀ u} =
        cylinderMarginal p S x₀ := fun S ↦ by
    rw [hp.measureReal_toMeasure_toPMF_eq_sum, cylinderMarginal_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∀ u ∈ S, y u = x₀ u
    · rw [Set.indicator_of_mem hy, ite_eq_left hy]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy]
  have hS1 : (fV ⁻¹' {a} ∩ (fB ⁻¹' {b} ∩ fC ⁻¹' {c})) =
      {x : Fin d → α | ∀ u ∈ ({v} ∪ (B : Set (Fin d)) ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fV, fB, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩ u ((rfl | huB) | huC)
      · exact h1.trans hx₀_v.symm
      · exact (h2 u huB).trans (hx₀_B u huB).symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      refine ⟨(h v (Or.inl (Or.inl rfl))).trans hx₀_v,
        fun u huB ↦ (h u (Or.inl (Or.inr huB))).trans (hx₀_B u huB),
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  have hS2 : fC ⁻¹' {c} = {x : Fin d → α | ∀ u ∈ (C : Set (Fin d)), x u = x₀ u} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, fC, funext_iff, Subtype.forall,
      Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h u huC ↦ (h u huC).trans (hx₀_C u huC).symm,
      fun h u huC ↦ (h u huC).trans (hx₀_C u huC)⟩
  have hS3 : (fV ⁻¹' {a} ∩ fC ⁻¹' {c}) =
      {x : Fin d → α | ∀ u ∈ ({v} ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fV, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h3⟩ u (rfl | huC)
      · exact h1.trans hx₀_v.symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      exact ⟨(h v (Or.inl rfl)).trans hx₀_v,
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  have hS4 : (fB ⁻¹' {b} ∩ fC ⁻¹' {c}) =
      {x : Fin d → α | ∀ u ∈ ((B : Set (Fin d)) ∪ (C : Set (Fin d))), x u = x₀ u} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fB, fC,
      funext_iff, Subtype.forall, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨h2, h3⟩ u (huB | huC)
      · exact (h2 u huB).trans (hx₀_B u huB).symm
      · exact (h3 u huC).trans (hx₀_C u huC).symm
    · intro h
      exact ⟨fun u huB ↦ (h u (Or.inl huB)).trans (hx₀_B u huB),
        fun u huC ↦ (h u (Or.inr huC)).trans (hx₀_C u huC)⟩
  rw [hS1, hS3, hS4, hS2, hp_eq, hp_eq, hp_eq, hp_eq]
  exact hmarg x₀

private lemma shannonEntropyRVReal_id_eq_finiteShannonEntropy {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ} (hp : IsProbDist p) :
    shannonEntropyRVReal id hp.toPMF.toMeasure = finiteShannonEntropy p := by
  rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure,
    hp.finiteShannonEntropy_eq_pmfShannonEntropyReal]

private lemma shannonEntropyRVReal_coord_eq_finiteShannonEntropy {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ} (hp : IsProbDist p)
    (v : Fin d) :
    shannonEntropyRVReal (fun x : Fin d → α ↦ x v) hp.toPMF.toMeasure =
      finiteShannonEntropy (nodeMarginal p v) := by
  classical
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, finiteShannonEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog ?_
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, nodeMarginal_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x v = a <;> simp [hx]

/-- **General Chow–Liu entropy decomposition** (valid for arbitrary tree-structured distributions
without strict positivity): for any tree-structured distribution `p` on `(T, root)`,
$H(p) = \sum_{v} H(p_{\{v\}}) - \sum_{v \neq \mathrm{root}} I(X_v; X_{\mathrm{pa}_T(v)})$. -/
theorem IsTreeStructured.shannonEntropy_eq_sum_sub_sum_mutualInfo {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) :
    finiteShannonEntropy p =
      (∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
        ∑ v ∈ Finset.univ.erase root,
          (mutualInfoRV (fun x : Fin d → α ↦ x v)
            (fun x : Fin d → α ↦ x (hT.treeParent root v)) hTS.1.toPMF.toMeasure).toReal := by
  classical
  let P := hTS.1.toPMF.toMeasure
  let D := rootedTreeDigraph T hT root
  have hD : D.IsAcyclic := isAcyclic_rootedTreeDigraph T hT root
  obtain ⟨σ₀, hσ₀⟩ := hD.exists_isTopologicalOrdering
  let σ : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d)).symm.trans σ₀
  have hσ_lt : ∀ ⦃u v : Fin d⦄, D.Adj u v → σ.symm u < σ.symm v := by
    intro u v huv
    have h1 := hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ₀ huv
    dsimp only [σ, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_apply]
    exact h1
  have hσ_anc_aux : ∀ (m : ℕ) {u v : Fin d}, T.vertexLength root v = m →
      hT.IsAncestor root u v → σ.symm u ≤ σ.symm v := by
    intro m
    induction m with
    | zero =>
      intro u v hv0 huv
      obtain rfl := (hT.vertexLength_eq_zero_iff.mp hv0).symm
      obtain rfl := hT.isAncestor_root_iff.mp huv
      exact le_rfl
    | succ m ih =>
      intro u v hvm huv
      by_cases huv_eq : u = v
      · subst huv_eq; exact le_rfl
      · have hvr : v ≠ root := fun h ↦ by subst h; rw [vertexLength_self] at hvm; omega
        have hchild : D.Adj (hT.treeParent root v) v := hT.isChild_treeParent hvr
        have hlt : σ.symm (hT.treeParent root v) < σ.symm v := hσ_lt hchild
        have h1 := hT.vertexLength_treeParent_add_one hvr
        have hpa_len : T.vertexLength root (hT.treeParent root v) = m := by omega
        have huv_pa : hT.IsAncestor root u (hT.treeParent root v) :=
          ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv).resolve_left huv_eq
        exact (ih hpa_len huv_pa).trans (le_of_lt hlt)
  have hσ_anc : ∀ ⦃u v : Fin d⦄, hT.IsAncestor root u v → σ.symm u ≤ σ.symm v :=
    fun u v huv ↦ hσ_anc_aux (T.vertexLength root v) rfl huv
  let ePerm : (Fin d → α) ≃ᵐ (∀ k : Fin d, α) :=
    ⟨⟨fun x k ↦ x (σ k), fun y v ↦ y (σ.symm v),
      fun x ↦ funext fun v ↦ by simp, fun y ↦ funext fun k ↦ by simp⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hH_perm : finiteShannonEntropy p =
      ∑ k : Fin d, condEntropyRVReal (fun x : Fin d → α ↦ x (σ k))
        (fun x : Fin d → α ↦ fun j : Fin k.val ↦ x (σ ⟨j.val, j.isLt.trans k.isLt⟩)) P := by
    rw [← shannonEntropyRVReal_id_eq_finiteShannonEntropy hTS.1,
      ← shannonEntropyRVReal_comp_equiv ePerm measurable_id.aemeasurable]
    exact shannonEntropyRVReal_pi_fin (P := P) fun k ↦ Measurable.of_discrete.aemeasurable
  have hterm : ∀ k : Fin d,
      condEntropyRVReal (fun x : Fin d → α ↦ x (σ k))
        (fun x : Fin d → α ↦ fun j : Fin k.val ↦ x (σ ⟨j.val, j.isLt.trans k.isLt⟩)) P =
      if σ k = root then finiteShannonEntropy (nodeMarginal p root)
      else finiteShannonEntropy (nodeMarginal p (σ k)) -
        (mutualInfoRV (fun x : Fin d → α ↦ x (σ k))
          (fun x : Fin d → α ↦ x (hT.treeParent root (σ k))) P).toReal := by
    intro k
    set v : Fin d := σ k
    let S : Finset (Fin d) := Finset.univ.image fun j : Fin k.val ↦ σ ⟨j.val, j.isLt.trans k.isLt⟩
    have hS_sub : (S : Set (Fin d)) ⊆ (hT.sector root v)ᶜ := by
      intro w hwS hw
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hwS
      obtain ⟨j, rfl⟩ := hwS
      have hle := hσ_anc hw
      simp only [v, Equiv.symm_apply_apply] at hle
      exact absurd hle (not_le_of_gt j.isLt)
    let fS : Fin k.val → (S : Set (Fin d)) :=
      fun j ↦ ⟨σ ⟨j.val, j.isLt.trans k.isLt⟩, by simp [S]⟩
    have hfS_bij : Function.Bijective fS := by
      refine ⟨fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj (σ.injective (Subtype.ext_iff.mp h))),
        fun ⟨w, hwS⟩ ↦ ?_⟩
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hwS
      obtain ⟨j, rfl⟩ := hwS
      exact ⟨j, rfl⟩
    let eS : (Fin k.val → α) ≃ᵐ (∀ w : (S : Set (Fin d)), α) :=
      ⟨Equiv.piCongrLeft (fun _ : (S : Set (Fin d)) ↦ α) (Equiv.ofBijective fS hfS_bij),
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hcompS : condEntropyRVReal (fun x : Fin d → α ↦ x v)
        (fun x : Fin d → α ↦ fun j : Fin k.val ↦ x (σ ⟨j.val, j.isLt.trans k.isLt⟩)) P =
        condEntropyRVReal (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ fun w : (S : Set (Fin d)) ↦ x w.1) P := by
      have hfn : (fun x : Fin d → α ↦ fun w : (S : Set (Fin d)) ↦ x w.1) =
          eS ∘ (fun x : Fin d → α ↦ fun j : Fin k.val ↦ x (σ ⟨j.val, j.isLt.trans k.isLt⟩)) := by
        funext x w; obtain ⟨w', hwS⟩ := w
        simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hwS
        obtain ⟨j, rfl⟩ := hwS
        simp [eS, Equiv.piCongrLeft, fS]
      rw [hfn, condEntropyRVReal_comp_equiv_right eS
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    by_cases hvr : v = root
    · rw [ite_eq_left hvr, hvr]
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hwS
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hwS
        obtain ⟨j, rfl⟩ := hwS
        have hle := hσ_anc (hT.isAncestor_root root (σ ⟨j.val, j.isLt.trans k.isLt⟩))
        rw [← hvr] at hle
        simp only [v, Equiv.symm_apply_apply] at hle
        exact absurd hle (not_le_of_gt j.isLt)
      have hk0 : k.val = 0 := by
        by_contra hk_ne
        have h0_lt : 0 < k.val := Nat.pos_of_ne_zero hk_ne
        have hmem : σ ⟨0, h0_lt.trans k.isLt⟩ ∈ S := by
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨0, h0_lt⟩, rfl⟩
        rw [hS_empty] at hmem; exact Finset.notMem_empty _ hmem
      let e0 : (Fin k.val → α) ≃ᵐ Unit :=
        ⟨⟨fun _ ↦ (), fun _ j ↦ absurd j.isLt (by omega),
          fun f ↦ funext fun j ↦ absurd j.isLt (by omega), fun _ ↦ rfl⟩,
          Measurable.of_discrete, Measurable.of_discrete⟩
      rw [← condEntropyRVReal_comp_equiv_right e0
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      change condEntropyRVReal (fun x : Fin d → α ↦ x root) (fun _ : Fin d → α ↦ ()) P = _
      rw [condEntropyRVReal_const_right () Measurable.of_discrete.aemeasurable,
        shannonEntropyRVReal_coord_eq_finiteShannonEntropy hTS.1 root]
    · rw [ite_eq_right hvr, hcompS]
      set pa : Fin d := hT.treeParent root v
      have hchild : D.Adj pa v := hT.isChild_treeParent hvr
      have hpa_lt : σ.symm pa < k := by simpa [v] using hσ_lt hchild
      have hpa_S : pa ∈ S := by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨(σ.symm pa).1, hpa_lt⟩, by simp⟩
      have hv_not_S : v ∉ S := fun hvS ↦ hS_sub hvS (hT.self_mem_sector root v)
      have hv_ne_pa : v ≠ pa := (hT.isChild_treeParent hvr).ne.symm
      have hdisj :
          Disjoint ({v} : Set (Fin d)) ((S.erase pa : Finset (Fin d)) : Set (Fin d)) := by
        rw [Finset.coe_erase, Set.disjoint_singleton_left]
        exact fun h ↦ hv_not_S h.1
      have hCI : configCondIndep hTS.1 {v}
          ((S.erase pa : Finset (Fin d)) : Set (Fin d))
          (({pa} : Finset (Fin d)) : Set (Fin d)) := by
        rw [Finset.coe_erase, Finset.coe_singleton]
        exact hTS.condIndep_of_separates (separates_sdiff_treeParent hT root hvr hS_sub)
      have hcmi0 := condMutualInfoRVReal_eq_zero_of_configCondIndep hTS.1 (S.erase pa) {pa}
        hdisj (Finset.notMem_singleton.mpr hv_ne_pa)
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase pa S)) hCI
      rw [condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable] at hcmi0
      let ePair : ((↥((S.erase pa : Finset (Fin d)) : Set (Fin d)) → α) ×
          (↥(({pa} : Finset (Fin d)) : Set (Fin d)) → α)) ≃ᵐ (∀ w : (S : Set (Fin d)), α) :=
        ⟨{ toFun := fun fg w ↦
             if hw : w.1 = pa then fg.2 ⟨pa, Finset.mem_singleton_self pa⟩
             else fg.1 ⟨w.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw, Finset.mem_coe.mp w.2⟩)⟩
           invFun := fun f ↦
             (fun w ↦ f ⟨w.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp w.2))⟩,
              fun _ ↦ f ⟨pa, hpa_S⟩)
           left_inv := fun ⟨f, g⟩ ↦ Prod.ext
             (funext fun ⟨w, hw⟩ ↦ by
               have hw_ne : w ≠ pa := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1
               simp [hw_ne])
             (funext fun ⟨w, hw⟩ ↦ by
               obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hw); simp)
           right_inv := fun f ↦ funext fun ⟨w, hwS⟩ ↦ by
             by_cases hw : w = pa <;> simp [hw] },
          Measurable.of_discrete, Measurable.of_discrete⟩
      let eSingleton : (↥(({pa} : Finset (Fin d)) : Set (Fin d)) → α) ≃ᵐ α :=
        ⟨{ toFun := fun f ↦ f ⟨pa, Finset.mem_singleton_self pa⟩
           invFun := fun a _ ↦ a
           left_inv := fun f ↦ funext fun ⟨w, hw⟩ ↦ by
             obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hw); rfl
           right_inv := fun _ ↦ rfl },
          Measurable.of_discrete, Measurable.of_discrete⟩
      have hce1 : condEntropyRVReal (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ fun w : (({pa} : Finset (Fin d)) : Set (Fin d)) ↦ x w.1) P =
          condEntropyRVReal (fun x : Fin d → α ↦ x v) (fun x : Fin d → α ↦ x pa) P := by
        have hfn : (fun x : Fin d → α ↦ x pa) = eSingleton ∘
            (fun x : Fin d → α ↦ fun w : (({pa} : Finset (Fin d)) : Set (Fin d)) ↦ x w.1) := rfl
        rw [hfn, condEntropyRVReal_comp_equiv_right eSingleton
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      have hce2 : condEntropyRVReal (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ ((fun w : ((S.erase pa : Finset (Fin d)) : Set (Fin d)) ↦ x w.1),
            (fun w : (({pa} : Finset (Fin d)) : Set (Fin d)) ↦ x w.1))) P =
          condEntropyRVReal (fun x : Fin d → α ↦ x v)
            (fun x : Fin d → α ↦ fun w : (S : Set (Fin d)) ↦ x w.1) P := by
        have hfn : (fun x : Fin d → α ↦ fun w : (S : Set (Fin d)) ↦ x w.1) =
            ePair ∘ (fun x : Fin d → α ↦
              ((fun w : ((S.erase pa : Finset (Fin d)) : Set (Fin d)) ↦ x w.1),
               (fun w : (({pa} : Finset (Fin d)) : Set (Fin d)) ↦ x w.1))) := by
          funext x ⟨w, hwS⟩; by_cases hw : w = pa <;> simp [ePair, hw]
        rw [hfn, condEntropyRVReal_comp_equiv_right ePair
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (U := fun x : Fin d → α ↦ x v) (V := fun x : Fin d → α ↦ x pa) (P := P)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      rw [shannonEntropyRVReal_coord_eq_finiteShannonEntropy hTS.1 v] at hmi
      linarith
  rw [hH_perm]
  simp_rw [hterm]
  have hreidx : (∑ k : Fin d, if σ k = root then finiteShannonEntropy (nodeMarginal p root)
      else finiteShannonEntropy (nodeMarginal p (σ k)) -
        (mutualInfoRV (fun x : Fin d → α ↦ x (σ k))
          (fun x : Fin d → α ↦ x (hT.treeParent root (σ k))) P).toReal) =
      ∑ v : Fin d, if v = root then finiteShannonEntropy (nodeMarginal p root)
      else finiteShannonEntropy (nodeMarginal p v) -
        (mutualInfoRV (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ x (hT.treeParent root v)) P).toReal :=
    Equiv.sum_comp σ (fun v : Fin d ↦ if v = root then finiteShannonEntropy (nodeMarginal p root)
      else finiteShannonEntropy (nodeMarginal p v) -
        (mutualInfoRV (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ x (hT.treeParent root v)) P).toReal)
  rw [hreidx]
  have hroot_mem : root ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ root
  rw [← Finset.add_sum_erase Finset.univ _ hroot_mem, ite_eq_left rfl,
    Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_erase.mp hv).1,
    Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ (fun v ↦ finiteShannonEntropy (nodeMarginal p v)) hroot_mem]
  ring

/-- Pushforward discrete Shannon entropy formula: for any finite-valued map `f` on `Fin d → Fin c`
and probability distribution `p`, `shannonEntropyRVReal f hp.toPMF.toMeasure` equals
`finiteShannonEntropy q` where `q y = ∑ x, if f x = y then p x else 0`. -/
theorem shannonEntropyRVReal_eq_finiteShannonEntropy_of_push {d c : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p)
    (f : (Fin d → Fin c) → β) (q : β → ℝ)
    (hq : ∀ y : β, q y = ∑ x : Fin d → Fin c, if f x = y then p x else 0) :
    shannonEntropyRVReal f hp.toPMF.toMeasure = finiteShannonEntropy q := by
  classical
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, finiteShannonEntropy_eq_sum_negMulLog]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg Real.negMulLog ?_
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, hq y]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : f x = y <;> simp [hx]

end ChainCMIAndChowLiu

end Papers.arxiv_2305_07751
end
