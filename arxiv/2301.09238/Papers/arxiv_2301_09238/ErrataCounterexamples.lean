module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gonçalves, Danilo Royer, Felipe
   Augusto Tasca, "Entropy of Local Homeomorphisms With Applications to Infinite Alphabet Shift
   Spaces", arXiv:2301.09238, https://arxiv.org/abs/2301.09238, DOI:
   https://doi.org/10.1093/imrn/rnad205. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09238.GraphExamplesEntropy
public import Papers.arxiv_2301_09238.RenewalEntropy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Source Discrepancy Witnesses and Sharp Repaired Counterexamples

This module collects compiling Lean 4 counterexamples on canonical carriers satisfying all standing
assumptions of `arXiv:2301.09238` (`main.tex`), paired with the
repaired formalizations from the main paper modules:

1. **Example 3.3 (`\label{siri}`, `main.tex:262`)**:
   `siri_oneBased_not_injective_and_witness_outside` shows that literal $1$-based cylinder bounds
   $1 \le j \le 3$ on $\prod_{n=0}^{\infty} \{0, 1\}$ make $\sigma(x)_i = x_{i+3}$ non-injective on
   the cylinder and exclude $x = 000111\dots$, whereas `cantorBlockShift` ($0$-based $0 \le j < 3$)
   is a clopen local homeomorphism satisfying `cantorBlockShift_dynDist_two_not_triangle`.
2. **Proposition 3.13(2) (`\label{compactopenprop}`, `main.tex:393`)**:
   `compactOpenProp_iterDom_next_empty` constructs a Deaconu–Renault system on `[0, 1]` with
   compact open $K = [0, 1]$ and $x \in K \cap \overline{\mathrm{Dom}(\sigma^1)}$ while
   $K \cap \mathrm{Dom}(\sigma^2) = \emptyset$, refuting the existence of an approximating
   sequence $x_m \in K \cap \mathrm{Dom}(\sigma^n)$ in the informal proof (repaired via
   `DR.spanCard_inter_closure_le_iterDom`).
3. **Lemma 6.5(3) (`\label{lemma02}`, `main.tex:730–732`)**:
   `lemma02_shifted_dynCover_mismatch` verifies on the $2$-petal rose shift at $n = 1, m = 1$
   that $\alpha_{n+m}$ has minimal subcover cardinality $8$, whereas the right-hand decomposition
   $\alpha_n \vee \sigma^{-n-1}(\alpha)_m$ written in the informal proof has minimal subcover
   cardinality $16$ and hence differs from $\alpha_{n+m}$ (repaired via
   `DR.subcoverMincard_dynCover_add_le`).
4. **Theorem 7.21 (`\label{sup dos subgrafos}`, `main.tex:1313–1358`)**:
   `subgraph_supremum_sink_counterexample` re-exports `GraphShift.sinkSubgraph_counterexample`,
   refuting the intermediate sink-free cylinder claims for finite subgraphs $H$ with sinks
   (repaired via `GraphShift.topologicalEntropy_eq_iSup_subgraph`).
5. **Example 7.23 (`\label{ex2}`, `main.tex:1441–1442`)**:
   `twoWayLadderSub_entropy_lt_log_two` proves that for every $m \ge 1$, the finite subgraph
   $H_m$ has topological entropy strictly less than $\log 2$, complementing
   `GraphShift.twoWayLadderSub_one_entropy_eq_zero` ($h(\sigma_{H_1}) = 0$) and showing why the
   lower bound $(2m - 2)2^{n-2} \le |\mathfrak{p}^n|$ fails while $\sup_m h(\sigma_{H_m}) = \log 2$
   remains true (`GraphShift.twoWayLadderGraph_entropy_eq_log_two`).
6. **Section 7.4 (`main.tex:1612–1613`)**:
   `renewalZeroPiece_not_union_edgeCylinders_and_not_mem_dom` exhibits `renewalZeroPoint` lying in
   $D_{(r(e), r(e)), F}$ and $D_{(r(e), r(e)), F \cup \{f_{m+1}\}}$ yet outside
   $\bigcup_{i \ge m+1} D_{f_i}$ and outside $\mathrm{Dom}(\sigma)$ (repaired in `RenewalEntropy`).

## Main declarations

* `Papers.arxiv_2301_09238.siri_oneBased_not_injective_and_witness_outside`
* `Papers.arxiv_2301_09238.compactOpenProp_iterDom_next_empty`
* `Papers.arxiv_2301_09238.lemma02_shifted_dynCover_mismatch`
* `Papers.arxiv_2301_09238.subgraph_supremum_sink_counterexample`
* `Papers.arxiv_2301_09238.twoWayLadderSub_entropy_lt_log_two`
* `Papers.arxiv_2301_09238.renewalZeroPiece_not_union_edgeCylinders_and_not_mem_dom`

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of all six source
discrepancies witnessed in this module.
-/

@[expose] public section

open ENNReal Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

/-! ### 1. Example 3.3: 1-Based vs 0-Based Cylinder Indexing -/

/-- On `ℕ → Bool`, for the `1`-based cylinder `{x | ∀ j ∈ {1, 2, 3}, x j = false}`, the `3`-shift
`x ↦ (fun i ↦ x (i + 3))` fails injectivity, and the sequence `fun i ↦ decide (3 ≤ i)`
(`000111...`) lies outside that `1`-based cylinder. -/
theorem siri_oneBased_not_injective_and_witness_outside :
    let cyl1Based : Set (ℕ → Bool) := {x | ∀ j, 1 ≤ j → j ≤ 3 → x j = false}
    let shift3 : (ℕ → Bool) → (ℕ → Bool) := fun x i ↦ x (i + 3)
    let xWitness : ℕ → Bool := fun i ↦ decide (3 ≤ i)
    ¬ Set.InjOn shift3 cyl1Based ∧ xWitness ∉ cyl1Based := by
  intro cyl1Based shift3 xWitness
  refine ⟨fun hinj ↦ ?_, fun hx ↦ ?_⟩
  · let a : ℕ → Bool := fun _ ↦ false
    let b : ℕ → Bool := fun i ↦ if i = 0 then true else false
    have ha : a ∈ cyl1Based := fun _ _ _ ↦ rfl
    have hb : b ∈ cyl1Based := fun j hj1 _ ↦ by
      simp only [b]; split_ifs with h0
      · omega
      · rfl
    have heq : shift3 a = shift3 b := funext fun i ↦ by simp [shift3, a, b]
    have hab := hinj ha hb heq
    have h0 := congrFun hab 0
    simp [a, b] at h0
  · have h3 := hx 3 (by norm_num) (by norm_num)
    simp [xWitness] at h3

/-! ### 2. Proposition 3.13(2): Empty Next-Iterate Domain -/

/-- A Deaconu–Renault system on `Set.Icc (0 : ℝ) 1` translating `(0, 1/2)` onto `(1/2, 1)`:
`K = Set.univ` is compact and open, `0 ∈ K ∩ closure (S.iterDom (2 - 1))`, yet
`K ∩ S.iterDom 2 = ∅`, showing that points in `K ∩ closure (S.iterDom (n - 1))` need not admit
approximations in `K ∩ S.iterDom n`. -/
theorem compactOpenProp_iterDom_next_empty :
    ∃ (S : DeaconuRenaultMap (Set.Icc (0 : ℝ) 1)) (K : Set (Set.Icc (0 : ℝ) 1)) (n : ℕ)
      (x : Set.Icc (0 : ℝ) 1),
      1 ≤ n ∧ IsCompact K ∧ IsOpen K ∧ x ∈ K ∩ closure (S.iterDom (n - 1)) ∧
        K ∩ S.iterDom n = ∅ := by
  let X := Set.Icc (0 : ℝ) 1
  let dom0 : Set X := Subtype.val ⁻¹' Set.Ioo (0 : ℝ) (1 / 2)
  let im0 : Set X := Subtype.val ⁻¹' Set.Ioo (1 / 2 : ℝ) 1
  have hdom_open : IsOpen dom0 := isOpen_Ioo.preimage continuous_subtype_val
  have him_open : IsOpen im0 := isOpen_Ioo.preimage continuous_subtype_val
  let e : OpenPartialHomeomorph X X :=
    { toFun := fun x ↦ ⟨min 1 ((x : ℝ) + 1 / 2), by have := x.2.1; positivity, by simp⟩
      invFun := fun y ↦
        ⟨max 0 ((y : ℝ) - 1 / 2), by simp, max_le zero_le_one (by have := y.2.2; linarith)⟩
      source := dom0
      target := im0
      map_source' := fun x hx ↦ by
        simp only [dom0, im0, Set.mem_preimage, Set.mem_Ioo] at hx ⊢
        rw [min_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩
      map_target' := fun y hy ↦ by
        simp only [dom0, im0, Set.mem_preimage, Set.mem_Ioo] at hy ⊢
        rw [max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩
      left_inv' := fun x hx ↦ by
        simp only [dom0, Set.mem_preimage, Set.mem_Ioo] at hx
        apply Subtype.ext
        dsimp only
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      right_inv' := fun y hy ↦ by
        simp only [im0, Set.mem_preimage, Set.mem_Ioo] at hy
        apply Subtype.ext
        dsimp only
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
      open_source := hdom_open
      open_target := him_open
      continuousOn_toFun :=
        ((continuous_const.min (continuous_subtype_val.add continuous_const)).subtype_mk
          _).continuousOn
      continuousOn_invFun :=
        ((continuous_const.max (continuous_subtype_val.sub continuous_const)).subtype_mk
          _).continuousOn }
  let S : DeaconuRenaultMap X :=
    { dom := dom0
      toFun := e
      isOpen_dom := hdom_open
      isLocalHomeomorphOn := fun _ hx ↦ ⟨e, hx, rfl⟩ }
  let x0 : X := ⟨0, le_rfl, zero_le_one⟩
  refine ⟨S, Set.univ, 2, x0, by omega, isCompact_univ, isOpen_univ, ?_, ?_⟩
  · refine ⟨mem_univ _, mem_closure_iff.mpr fun U hU hx0 ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x0 hx0
    let t : ℝ := min (1 / 4) (r / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
    let y : X := ⟨t, ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    refine ⟨y, hball ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    · rw [show (2 : ℕ) - 1 = 1 from rfl, DeaconuRenaultMap.iterDom_one]
      exact ⟨ht_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  · ext y
    simp only [Set.univ_inter, Set.mem_empty_iff_false, iff_false]
    intro hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, DeaconuRenaultMap.mem_iterDom_succ,
      DeaconuRenaultMap.iterDom_one] at hy
    have h1 : (y : ℝ) < 1 / 2 := hy.1.2
    have h2 : 0 < (y : ℝ) := hy.1.1
    have h3 : ((S.toFun y : X) : ℝ) < 1 / 2 := hy.2.2
    dsimp only [S, e, OpenPartialHomeomorph.coe_mk] at h3
    rw [min_eq_right (by linarith)] at h3
    linarith

/-! ### 3. Lemma 6.5(3): Shifted Preimage Cover Index -/

section Lemma02Counterexample

private def rose2Graph : DirectedGraph Unit Bool where
  source _ := ()
  range _ := ()

private lemma rose2Graph_hasNoSinks : rose2Graph.HasNoSinks := fun () ↦ ⟨false, rfl⟩

private lemma rose2Graph_isFinite : rose2Graph.IsFinite := ⟨inferInstance, inferInstance⟩

private lemma subcoverMincard_univ_partition {X ι : Type*} [Fintype ι]
    (P : ι → Set X) (hdisj : Pairwise (Disjoint on P))
    (hne : ∀ i, (P i).Nonempty) (hcov : (Set.univ : Set X) ⊆ ⋃ i, P i) :
    Dynamics.subcoverMincard (Set.univ : Set X) (Set.range P) = Fintype.card ι := by
  classical
  refine le_antisymm ?_ ?_
  · refine (Dynamics.subcoverMincard_le_card (G := Finset.univ.image P)
      (by intro _ hA; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨i, rfl⟩)
      fun x _ ↦ ?_).trans (WithTop.coe_le_coe.mpr Finset.card_image_le)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov (mem_univ x))
    exact mem_iUnion₂.mpr ⟨P i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hxi⟩
  · refine le_iInf fun G ↦ le_iInf fun hG_sub ↦ le_iInf fun hG_cov ↦ ?_
    have himg : ∀ i : ι, P i ∈ G := fun i ↦ by
      obtain ⟨x, hxi⟩ := hne i
      obtain ⟨A, hAG, hxA⟩ := mem_iUnion₂.mp (hG_cov (mem_univ x))
      obtain ⟨j, rfl⟩ := hG_sub hAG
      by_cases hij : i = j
      · rwa [hij]
      · exact absurd hxA (Set.disjoint_left.mp (hdisj hij) hxi)
    have hP_inj : Function.Injective P := fun i j hij ↦ by
      by_contra hne_ij
      obtain ⟨x, hxi⟩ := hne i
      exact Set.disjoint_left.mp (hdisj hne_ij) hxi (hij ▸ hxi)
    calc (Fintype.card ι : ℕ∞)
        = ((Finset.univ.image P).card : ℕ∞) := by
          rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ]
      _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr
          (Finset.card_le_card fun _ hA ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; exact himg i)

private lemma rose2_iterPreimage_edgeCylinder (j : ℕ) (b : Bool) :
    let S := GraphShift.shiftDeaconuRenaultMap rose2Graph rose2Graph_hasNoSinks
      rose2Graph_isFinite.isRowFinite
    S.iterPreimage j (rose2Graph.edgeCylinder [b]) =
      {x | rose2Graph.edgeAt rose2Graph_isFinite.isRowFinite x j = b} := by
  intro S
  have hrf := rose2Graph_isFinite.isRowFinite
  ext x
  rw [DeaconuRenaultMap.mem_iterPreimage]
  have hdom : ∀ x, x ∈ S.iterDom j := by
    induction j with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [DeaconuRenaultMap.mem_iterDom_succ]
      refine ⟨?_, ih (S.toFun x)⟩
      rw [GraphShift.shiftDeaconuRenaultMap_dom_eq_univ]; trivial
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ⟨hdom x, ?_⟩⟩
  · have h0 := (rose2Graph.mem_edgeCylinder_iff_edgeAt hrf).mp hx 0 (by simp)
    simpa [S, GraphShift.shiftDeaconuRenaultMap_toFun,
      GraphShift.edgeAt_iterate_shiftFun rose2Graph hrf j x 0] using h0
  · rw [rose2Graph.mem_edgeCylinder_iff_edgeAt hrf]
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [S, GraphShift.shiftDeaconuRenaultMap_toFun,
      GraphShift.edgeAt_iterate_shiftFun rose2Graph hrf j x 0] using hx

private lemma rose2_edgeCylinder_ofFn (k : ℕ) (w : Fin k → Bool) :
    rose2Graph.edgeCylinder (List.ofFn w) =
      ⋂ j : Fin k,
        {x | rose2Graph.edgeAt rose2Graph_isFinite.isRowFinite x j.1 = w j} := by
  have hrf := rose2Graph_isFinite.isRowFinite
  ext x
  rw [rose2Graph.mem_edgeCylinder_iff_edgeAt hrf, mem_iInter]
  simp only [List.length_ofFn, mem_ofPred_eq]
  refine ⟨fun h j ↦ by simpa [List.getElem_ofFn] using h j.1 j.2, fun h i hi ↦ ?_⟩
  simpa [List.getElem_ofFn] using h ⟨i, hi⟩

/-- On the `2`-petal rose shift `S`, for the basic `1`-edge clopen cover `α` of `Y = Set.univ`
and `n = 1, m = 1`, the cover `dynCover S α (1 + 1)` has minimal subcover cardinality `8`, whereas
the shifted join `coverJoin (dynCover S α 1) (dynCover S (coverPreimage S (1 + 1) α) 1)` has
minimal subcover cardinality `16` and is therefore strictly distinct from `dynCover S α (1 + 1)`.
-/
theorem lemma02_shifted_dynCover_mismatch :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : DeaconuRenaultMap X)
      (α : Set (Set X)) (Y : Set X) (n m : ℕ),
      1 ≤ n ∧ 1 ≤ m ∧ Dynamics.IsOpenCover Y α ∧
        Dynamics.subcoverMincard (DR.dynSubset S Y (n + m)) (DR.dynCover S α (n + m)) = 8 ∧
        Dynamics.subcoverMincard (DR.dynSubset S Y (n + m))
          (Dynamics.coverJoin (DR.dynCover S α n)
            (DR.dynCover S (DR.coverPreimage S (n + 1) α) m)) = 16 ∧
        DR.dynCover S α (n + m) ≠
          Dynamics.coverJoin (DR.dynCover S α n)
            (DR.dynCover S (DR.coverPreimage S (n + 1) α) m) := by
  classical
  let hrf := rose2Graph_isFinite.isRowFinite
  let S := GraphShift.shiftDeaconuRenaultMap rose2Graph rose2Graph_hasNoSinks hrf
  let α : Set (Set rose2Graph.toUltragraph.ShiftPoint) :=
    {rose2Graph.edgeCylinder [false], rose2Graph.edgeCylinder [true]}
  have hα_open : Dynamics.IsOpenCover Set.univ α := by
    refine ⟨fun A hA ↦ ?_, fun x _ ↦ ?_⟩
    · rcases hA with rfl | rfl <;> exact rose2Graph.isOpen_edgeCylinder _
    · cases hb : rose2Graph.edgeAt hrf x 0
      · refine mem_sUnion.mpr ⟨rose2Graph.edgeCylinder [false], Or.inl rfl, ?_⟩
        rw [rose2Graph.mem_edgeCylinder_iff_edgeAt hrf]; intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hb
      · refine mem_sUnion.mpr ⟨rose2Graph.edgeCylinder [true], Or.inr (mem_singleton _), ?_⟩
        rw [rose2Graph.mem_edgeCylinder_iff_edgeAt hrf]; intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hb
  have hY_sub : DR.dynSubset S Set.univ (1 + 1) = Set.univ := by
    ext x; simp only [DR.mem_dynSubset_iff, mem_univ, iff_true]
    intro k; rw [DeaconuRenaultMap.mem_iterPreimage]
    refine ⟨?_, trivial⟩
    have hdom_all : ∀ m (z : rose2Graph.toUltragraph.ShiftPoint), z ∈ S.iterDom m := fun m ↦ by
      induction m with
      | zero => intro z; simp
      | succ j ih =>
        intro z; rw [DeaconuRenaultMap.mem_iterDom_succ]
        exact ⟨by rw [GraphShift.shiftDeaconuRenaultMap_dom_eq_univ]; trivial, ih (S.toFun z)⟩
    exact hdom_all k.1 x
  let P : ∀ k : ℕ, (Fin k → Bool) → Set rose2Graph.toUltragraph.ShiftPoint := fun k w ↦
    rose2Graph.edgeCylinder (List.ofFn w)
  have hP_disj : ∀ k, Pairwise (Disjoint on P k) := fun k w₁ w₂ hne ↦ by
    change Disjoint (P k w₁) (P k w₂)
    rw [Set.disjoint_left]; intro x hx1 hx2
    dsimp only [P] at hx1 hx2
    rw [rose2_edgeCylinder_ofFn k w₁, mem_iInter] at hx1
    rw [rose2_edgeCylinder_ofFn k w₂, mem_iInter] at hx2
    apply hne; funext j
    exact (hx1 j).symm.trans (hx2 j)
  have hP_ne : ∀ k w, (P k w).Nonempty := fun k w ↦ by
    refine ⟨.inf ⟨fun n ↦ if hn : n < k then w ⟨n, hn⟩ else false, fun _ ↦ by
      rw [rose2Graph.toUltragraph_source, rose2Graph.toUltragraph_range, mem_singleton_iff]⟩, ?_⟩
    dsimp only [P]
    rw [rose2_edgeCylinder_ofFn k w, mem_iInter]
    intro j; simp only [mem_ofPred_eq, edgeAt_inf, dite_eq_left j.isLt]
  have hP_cov : ∀ k, (Set.univ : Set rose2Graph.toUltragraph.ShiftPoint) ⊆ ⋃ w, P k w :=
    fun k x _ ↦ by
      refine mem_iUnion.mpr ⟨fun j : Fin k ↦ rose2Graph.edgeAt hrf x j.1, ?_⟩
      dsimp only [P]
      rw [rose2_edgeCylinder_ofFn k _]; simp
  have hmem_alpha : ∀ b : Bool, rose2Graph.edgeCylinder [b] ∈ α := by
    intro b; cases b
    · exact Or.inl rfl
    · exact Or.inr (mem_singleton _)
  have hdyn2 : DR.dynCover S α (1 + 1) = Set.range (P 3) := by
    ext E
    simp only [DR.mem_dynCover_iff, mem_range]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hw_ex : ∀ j : Fin 3, ∃ b : Bool, A j = rose2Graph.edgeCylinder [b] := fun j ↦
        (hA j).elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, mem_singleton_iff.mp h⟩
      choose w hw using hw_ex
      refine ⟨w, ?_⟩
      dsimp only [P]
      rw [rose2_edgeCylinder_ofFn 3 w]
      refine iInter_congr fun j ↦ ?_
      rw [hw j, rose2_iterPreimage_edgeCylinder j.1 (w j)]
    · rintro ⟨w, rfl⟩
      refine ⟨fun j ↦ rose2Graph.edgeCylinder [w j], fun j ↦ hmem_alpha (w j), ?_⟩
      dsimp only [P]
      rw [rose2_edgeCylinder_ofFn 3 w]
      refine iInter_congr fun j ↦ ?_
      rw [rose2_iterPreimage_edgeCylinder j.1 (w j)]
  have hjoin : Dynamics.coverJoin (DR.dynCover S α 1)
      (DR.dynCover S (DR.coverPreimage S (1 + 1) α) 1) = Set.range (P 4) := by
    ext E
    simp only [Dynamics.mem_coverJoin_iff, DR.mem_dynCover_iff, DR.mem_coverPreimage_iff,
      mem_range]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B', hB', rfl⟩, rfl⟩
      choose B hB hBeq using fun j : Fin 2 ↦ hB' j
      have hu_ex : ∀ j : Fin 2, ∃ b : Bool, A j = rose2Graph.edgeCylinder [b] := fun j ↦
        (hA j).elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, mem_singleton_iff.mp h⟩
      have hv_ex : ∀ j : Fin 2, ∃ b : Bool, B j = rose2Graph.edgeCylinder [b] := fun j ↦
        (hB j).elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, mem_singleton_iff.mp h⟩
      choose u hu using hu_ex
      choose v hv using hv_ex
      let w : Fin 4 → Bool := fun j ↦
        if hj : j.1 < 2 then u ⟨j.1, hj⟩ else v ⟨j.1 - 2, by omega⟩
      refine ⟨w, ?_⟩
      dsimp only [P]
      rw [rose2_edgeCylinder_ofFn 4 w]
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [hu j, rose2_iterPreimage_edgeCylinder]
          have hx' := hx ⟨j.1, by omega⟩
          dsimp only [w] at hx'
          rwa [dite_eq_left j.isLt] at hx'
        · rw [← hBeq j, hv j, ← S.iterPreimage_add (1 + 1) j.1,
            rose2_iterPreimage_edgeCylinder]
          have hx' := hx ⟨1 + 1 + j.1, by omega⟩
          dsimp only [w] at hx'
          rw [dite_eq_right (by omega : ¬ (1 + 1 + j.1 < 2))] at hx'
          simpa only [mem_ofPred_eq, show 1 + 1 + j.1 - 2 = j.1 by omega] using hx'
      · rintro ⟨hL, hR⟩ j
        by_cases hj : j.1 < 2
        · have hjL := hL ⟨j.1, hj⟩
          rw [hu ⟨j.1, hj⟩, rose2_iterPreimage_edgeCylinder] at hjL
          dsimp only [w]; rw [dite_eq_left hj]; exact hjL
        · have hjR := hR ⟨j.1 - 2, by omega⟩
          rw [← hBeq ⟨j.1 - 2, by omega⟩, hv ⟨j.1 - 2, by omega⟩,
            ← S.iterPreimage_add (1 + 1) (j.1 - 2),
            rose2_iterPreimage_edgeCylinder] at hjR
          dsimp only [w]; rw [dite_eq_right hj]
          simpa only [mem_ofPred_eq, show 1 + 1 + (j.1 - 2) = j.1 by omega] using hjR
    · rintro ⟨w, rfl⟩
      refine ⟨⋂ j : Fin 2, S.iterPreimage j.1 (rose2Graph.edgeCylinder [w ⟨j.1, by omega⟩]),
        ⟨fun j ↦ rose2Graph.edgeCylinder [w ⟨j.1, by omega⟩],
          fun j ↦ hmem_alpha _, rfl⟩,
        ⋂ j : Fin 2, S.iterPreimage j.1 (S.iterPreimage (1 + 1)
          (rose2Graph.edgeCylinder [w ⟨j.1 + 2, by omega⟩])),
        ⟨fun j ↦ S.iterPreimage (1 + 1) (rose2Graph.edgeCylinder [w ⟨j.1 + 2, by omega⟩]),
          fun j ↦ ⟨rose2Graph.edgeCylinder [w ⟨j.1 + 2, by omega⟩],
            hmem_alpha _, rfl⟩, rfl⟩,
        ?_⟩
      dsimp only [P]
      rw [rose2_edgeCylinder_ofFn 4 w]
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [rose2_iterPreimage_edgeCylinder]; exact hx ⟨j.1, by omega⟩
        · rw [← S.iterPreimage_add (1 + 1) j.1, rose2_iterPreimage_edgeCylinder]
          simpa [Nat.add_comm] using hx ⟨j.1 + 2, by omega⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j.1 < 2
        · have h1j := h1 ⟨j.1, hj⟩
          rw [rose2_iterPreimage_edgeCylinder] at h1j
          exact h1j
        · have h2j := h2 ⟨j.1 - 2, by omega⟩
          rw [← S.iterPreimage_add (1 + 1) (j.1 - 2), rose2_iterPreimage_edgeCylinder,
            show 1 + 1 + (j.1 - 2) = j.1 by omega, mem_ofPred_eq] at h2j
          convert h2j using 2; ext; dsimp; omega
  have hcard3 : Dynamics.subcoverMincard (Set.univ : Set rose2Graph.toUltragraph.ShiftPoint)
      (Set.range (P 3)) = 8 := by
    rw [subcoverMincard_univ_partition (P 3) (hP_disj 3) (hP_ne 3) (hP_cov 3)]
    norm_num
  have hcard4 : Dynamics.subcoverMincard (Set.univ : Set rose2Graph.toUltragraph.ShiftPoint)
      (Set.range (P 4)) = 16 := by
    rw [subcoverMincard_univ_partition (P 4) (hP_disj 4) (hP_ne 4) (hP_cov 4)]
    norm_num
  refine ⟨rose2Graph.toUltragraph.ShiftPoint, inferInstance, S, α, Set.univ, 1, 1,
    le_rfl, le_rfl, hα_open, ?_, ?_, fun heq ↦ ?_⟩
  · rw [hY_sub, hdyn2, hcard3]
  · rw [hY_sub, hjoin, hcard4]
  · have h8 : (8 : ℕ∞) = 16 := by rw [← hcard3, ← hdyn2, heq, hjoin, hcard4]
    norm_num at h8

end Lemma02Counterexample

/-! ### 4. Theorem 7.21: Finite Subgraphs with Sinks -/

/-- Re-export of `GraphShift.sinkSubgraph_counterexample` witnessing that a finite subgraph `H`
of a sink-free graph `G` may contain a sink edge `e1` whose ambient cylinder `G.edgeCylinder [e1.1]`
is nonempty while no infinite path in `H` starts with `e1`, yielding distinct minimal subcover
cardinalities (`2 ≠ 1`). -/
theorem subgraph_supremum_sink_counterexample :
    ∃ (G : DirectedGraph Bool (Fin 3)) (H : G.Subgraph) (e0 e1 : H.edges),
      G.IsRowFinite ∧ G.HasNoSinks ∧ H.IsFinite ∧
      e0.1 = 0 ∧ e1.1 = 1 ∧
      (G.edgeCylinder [e1.1]).Nonempty ∧
      (∀ γ : H.toDirectedGraph.toUltragraph.InfPath, γ.1 0 ≠ e1) ∧
      Dynamics.subcoverMincard
        (G.edgeCylinder [(0 : Fin 3)] ∪ G.edgeCylinder [(1 : Fin 3)])
        {G.edgeCylinder [(0 : Fin 3)], G.edgeCylinder [(1 : Fin 3)]} = 2 ∧
      Dynamics.subcoverMincard
        (Set.univ : Set H.toDirectedGraph.toUltragraph.InfPath)
        ({{γ | γ.1 0 = e0}, {γ | γ.1 0 = e1}} :
          Set (Set H.toDirectedGraph.toUltragraph.InfPath)) = 1 :=
  GraphShift.sinkSubgraph_counterexample

/-! ### 5. Example 7.23: Strict Entropy Gap on Every `H_m` -/

/-- For every `m ≥ 1`, the finite ladder subgraph `twoWayLadderSub m` has topological entropy
strictly less than `ENNReal.ofReal (Real.log 2)` (at `m = 1`,
`GraphShift.twoWayLadderSub_one_entropy_eq_zero` gives `0`). -/
theorem twoWayLadderSub_entropy_lt_log_two {m : ℕ} (hm : 1 ≤ m) :
    GraphShift.Subgraph.subgraphTopologicalEntropy (GraphShift.twoWayLadderSub m)
        (GraphShift.twoWayLadderSub_isFinite m) < ENNReal.ofReal (Real.log 2) := by
  rw [GraphShift.twoWayLadderSub_subgraphTopologicalEntropy hm]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ m + 2)
  have hθ_pos : 0 < Real.pi / ((m : ℝ) + 2) := div_pos Real.pi_pos (by positivity)
  have hθ_le : Real.pi / ((m : ℝ) + 2) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm3
  have hθ_lt_pi : Real.pi / ((m : ℝ) + 2) < Real.pi := hθ_le.trans_lt (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos (Real.pi / ((m : ℝ) + 2)) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hcos_ge : 1 / 2 ≤ Real.cos (Real.pi / ((m : ℝ) + 2)) := by
    simpa [Real.cos_pi_div_three] using
      Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
  have harg_pos : 0 < 2 * Real.cos (Real.pi / ((m : ℝ) + 2)) := by linarith
  have harg_lt : 2 * Real.cos (Real.pi / ((m : ℝ) + 2)) < 2 := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)).mpr
    (Real.log_lt_log harg_pos harg_lt)

/-! ### 6. Section 7.4: Boundary Point `renewalZeroPoint` in `D_{(r(e), r(e)), F}` -/

/-- In the Renewal shift ultragraph, the length-`0` boundary point
`renewalZeroPoint = (r(e), r(e))` belongs to `renewalZeroPiece m` (`D_{(r(e), r(e)), F_m}`) and
`renewalZeroPiece (m + 1)`, does not belong to `renewalShiftMap.dom` (hence lies outside
`renewalShiftMap.iterPreimage 1 (renewalZeroPiece m)`), and does not belong to any `1`-edge
cylinder `D_{f_i}`. -/
theorem renewalZeroPiece_not_union_edgeCylinders_and_not_mem_dom (m : ℕ) :
    renewalZeroPoint ∈ renewalZeroPiece m ∧
      renewalZeroPoint ∉ renewalShiftMap.dom ∧
      renewalZeroPoint ∉ renewalShiftMap.iterPreimage 1 (renewalZeroPiece m) ∧
      renewalZeroPoint ∈ renewalZeroPiece (m + 1) ∧
      ∀ (i : ℕ) (hsub : renewalUltragraph.range (some i) ⊆
          renewalUltragraph.pathRange [some i] (by simp)),
        renewalZeroPoint ∉ renewalUltragraph.cylinder
          (.pos [some i] (by simp) (renewalUltragraph.isPath_singleton _)
            (renewalUltragraph.range (some i)) (.range _) hsub) := by
  refine ⟨mem_renewalZeroPiece_iff.mpr (Or.inl rfl), ?_, ?_,
    mem_renewalZeroPiece_iff.mpr (Or.inl rfl), fun i hsub hmem ↦ ?_⟩
  · rw [renewalShiftMap_dom_eq_compl_zero]; simp
  · rw [DeaconuRenaultMap.iterPreimage_one, renewalShiftMap_dom_eq_compl_zero]
    intro ⟨h, _⟩; exact h rfl
  · have hlen := (renewalUltragraph.mem_cylinder_length_le hmem).1
    rw [renewalZeroPoint_length] at hlen; simp at hlen

end Papers.arxiv_2301_09238
