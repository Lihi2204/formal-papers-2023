module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.LabeledStallings
public import Papers.arxiv_2310_18923.Silhouette

/-!
# Concrete Stallings Graphs and Silhouetting Examples

Formalization of Examples 2.1 and 3.5 of Bassino, Nicaud, and Weil, *Random Generation of
Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`): the three
labeled Stallings graphs of Figure 1 (`exampleHGraph`, `exampleKGraph`, `exampleLGraph`), their
accepted subgroups (`exampleH`, `exampleK`, `exampleL`, plus a counterexample showing that the
literal third generator $a^{(ab)^3}$ printed for $L$ in the caption of Figure 1 does not lie in
the subgroup accepted by the bottom graph whereas $a^{(ab)^{-3}}$ yields exact equality), and
their silhouettes (`silh exampleHGraph = exampleHGraph`, `silh exampleKGraph = delta2`, and
`silh exampleLGraph = exampleHGraph`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups
open Finset WeakLabeledGraph

/-! ### 1. Finite Graph Construction, Word Reduction, and Subgroup Verification Helpers -/

private def natStep (n : ℕ) (a b : ℕ → Option ℕ) (u : ℕ) : Letter → Option ℕ
  | .a => a u | .b => b u | .bInv => (List.range (n + 1)).find? (fun x ↦ b x == some u)
private def natWalk (n : ℕ) (a b : ℕ → Option ℕ) : ℕ → List Letter → Option ℕ
  | u, [] => some u | u, l :: w => (natStep n a b u l).bind (fun v ↦ natWalk n a b v w)

private lemma natWalk_rtg {n : ℕ} {a b : ℕ → Option ℕ} {u v : ℕ} {w : List Letter}
    (h : natWalk n a b u w = some v) : Relation.ReflTransGen (NatAdj a b) u v := by
  induction w generalizing u with
  | nil => simp only [natWalk, Option.some.injEq] at h; subst h; exact .refl
  | cons l t ih =>
    simp only [natWalk] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
    refine Relation.ReflTransGen.head ?_ (ih ht); rw [natAdj_iff]
    cases l with
    | a => exact Or.inl hs | b => exact Or.inr (Or.inl hs)
    | bInv => exact Or.inr (Or.inr (by simpa only [beq_iff_eq] using List.find?_some hs))

private lemma rtg_symm' {a b : ℕ → Option ℕ} (ha : ∀ {u v}, a u = some v → a v = some u)
    {u v : ℕ} (h : Relation.ReflTransGen (NatAdj a b) u v) :
    Relation.ReflTransGen (NatAdj a b) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    refine Relation.ReflTransGen.head ?_ ih; rw [natAdj_iff] at hxy ⊢
    rcases hxy with h | h | h; exacts [Or.inl (ha h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

private def mkWeakGraph (n : ℕ) (hn : 1 ≤ n) (a b : ℕ → Option ℕ) (path : ℕ → List Letter)
    (ha_out : ∀ u, u ∉ Icc 1 n → a u = none) (hb_out : ∀ u, u ∉ Icc 1 n → b u = none)
    (ha_mem : ∀ u ∈ Icc 1 n, (a u).elim true (fun v ↦ decide (v ∈ Icc 1 n)) = true)
    (ha_symm : ∀ u ∈ Icc 1 n, (a u).elim true (fun v ↦ decide (a v = some u)) = true)
    (hb_mem : ∀ u ∈ Icc 1 n, (b u).elim true (fun v ↦ decide (v ∈ Icc 1 n)) = true)
    (hb_inj : ∀ u₁ ∈ Icc 1 n, ∀ u₂ ∈ Icc 1 n, b u₁ ≠ none → b u₁ = b u₂ → u₁ = u₂)
    (hb_tri : ∀ u ∈ Icc 1 n,
      (b u).elim true (fun v ↦ (b v).elim true (fun w ↦ decide (b w = some u))) = true)
    (hhasA : ∀ v ∈ Icc 1 n, (a v).isSome)
    (hhasB : ∀ v ∈ Icc 1 n, (b v).isSome ∨ ∃ u ∈ Icc 1 n, b u = some v)
    (hwalk : ∀ v ∈ Icc 1 n, natWalk n a b 1 (path v) = some v) : WeakLabeledGraph :=
  have ha_m : ∀ {u v}, a u = some v → u ∈ Icc 1 n ∧ v ∈ Icc 1 n := fun {u _} h ↦ by
    have hu : u ∈ Icc 1 n := by by_contra hnu; rw [ha_out u hnu] at h; simp at h
    have hv := ha_mem u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  have ha_s : ∀ {u v}, a u = some v → a v = some u := fun {u _} h ↦ by
    have hs := ha_symm u (ha_m h).1; rw [h] at hs; exact of_decide_eq_true hs
  have hb_m : ∀ {u v}, b u = some v → u ∈ Icc 1 n ∧ v ∈ Icc 1 n := fun {u _} h ↦ by
    have hu : u ∈ Icc 1 n := by by_contra hnu; rw [hb_out u hnu] at h; simp at h
    have hv := hb_mem u hu; rw [h] at hv; exact ⟨hu, of_decide_eq_true hv⟩
  { verts := Icc 1 n, verts_pos := fun v hv ↦ (mem_Icc.mp hv).1
    verts_nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    aEdge := a, bEdge := b, aEdge_mem := ha_m, aEdge_symm := ha_s, bEdge_mem := hb_m
    bEdge_inj := fun h₁ h₂ ↦
      hb_inj _ (hb_m h₁).1 _ (hb_m h₂).1 (by simp [h₁]) (h₁.trans h₂.symm)
    bEdge_tri := fun h₁ h₂ ↦ by
      have ht := hb_tri _ (hb_m h₁).1
      rw [h₁, Option.elim_some, h₂, Option.elim_some] at ht; exact of_decide_eq_true ht
    connected := fun u hu v hv ↦
      (rtg_symm' ha_s (natWalk_rtg (hwalk u hu))).trans (natWalk_rtg (hwalk v hv))
    hasA := hhasA, hasB := hhasB }

private lemma combType_eq_of_Icc {Γ : WeakLabeledGraph} {n k₂ k₃ l₂ l₃ : ℕ}
    (hv : Γ.verts = Icc 1 n)
    (hk₂ : ((Icc 1 n).filter fun v ↦ (Γ.aEdge v).isSome ∧ Γ.aEdge v ≠ some v).card / 2 = k₂)
    (hk₃ : ((Icc 1 n).filter fun v ↦
      (Γ.bEdge v).elim false (fun w ↦ decide (w ≠ v ∧ Γ.bEdge w = none))).card = k₃)
    (hl₂ : ((Icc 1 n).filter fun v ↦ Γ.aEdge v = some v).card = l₂)
    (hl₃ : ((Icc 1 n).filter fun v ↦ Γ.bEdge v = some v).card = l₃) :
    Γ.combType = ⟨n, k₂, k₃, l₂, l₃⟩ := by
  classical
  ext
  · rw [combType_n, hv, Nat.card_Icc]; dsimp only; omega
  · rw [combType_k₂, hv]; exact hk₂
  · rw [combType_k₃, hv, ← hk₃]; dsimp only; congr 1; refine filter_congr fun v _ ↦ ?_
    cases h : Γ.bEdge v with
    | none => simp
    | some w =>
      simp only [Option.elim_some, decide_eq_true_eq]
      exact ⟨fun ⟨_, hne, hz, hbz⟩ ↦ by cases Option.some.inj hz; exact ⟨hne, hbz⟩,
        fun ⟨hne, hbw⟩ ↦ ⟨w, hne, rfl, hbw⟩⟩
  · rw [combType_l₂, hv]; exact hl₂
  · rw [combType_l₃, hv]; exact hl₃

private def weakToReduced {n : ℕ} (Γ : WeakLabeledGraph) (hv : Γ.verts = Icc 1 n)
    (hn : 1 ≤ n) : LabeledReducedGraph n :=
  { root := 1, root_mem := mem_Icc.mpr ⟨le_rfl, hn⟩, aEdge := Γ.aEdge, bEdge := Γ.bEdge
    aEdge_mem := fun h ↦ hv ▸ Γ.aEdge_mem h, aEdge_symm := Γ.aEdge_symm
    bEdge_mem := fun h ↦ hv ▸ Γ.bEdge_mem h, bEdge_inj := Γ.bEdge_inj, bEdge_tri := Γ.bEdge_tri
    connected := fun u hu v hv' ↦ Γ.connected u (hv.symm ▸ hu) v (hv.symm ▸ hv')
    hasA := fun v hv' _ ↦ Γ.hasA v (hv.symm ▸ hv')
    hasB := fun v hv' _ ↦ hv ▸ Γ.hasB v (hv.symm ▸ hv') }

private lemma opt_map_eq_some_iff {α : Type*} {p : α → Prop} {o : Option {x // p x}}
    {v : {x // p x}} {r : Option α} (h : o.map Subtype.val = r) : o = some v ↔ r = some v.1 := by
  subst h; cases o <;> simp [Subtype.ext_iff]

private lemma toPSLGraph_step_iff {n : ℕ} (Γ : LabeledReducedGraph n)
    (u v : Icc 1 n) (l : Letter) :
    Γ.toPSLGraph.step u l = some v ↔ natStep n Γ.aEdge Γ.bEdge u.1 l = some v.1 := by
  cases l with
  | a => rw [PSLGraph.step_a]; exact opt_map_eq_some_iff (Γ.toPSLGraph_aEdge u)
  | b => rw [PSLGraph.step_b]; exact opt_map_eq_some_iff (Γ.toPSLGraph_bEdge u)
  | bInv =>
    rw [PSLGraph.step_bInv_eq_some_iff, opt_map_eq_some_iff (Γ.toPSLGraph_bEdge v)]
    dsimp only [natStep]
    refine ⟨fun hb ↦ ?_, fun hf ↦ by simpa only [beq_iff_eq] using List.find?_some hf⟩
    cases hf : (List.range (n + 1)).find? (fun x ↦ Γ.bEdge x == some u.1) with
    | none =>
      have hn := List.find?_eq_none.mp hf v.1
        (List.mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp v.2).2))
      simp [hb] at hn
    | some w =>
      exact congr_arg some (Γ.bEdge_inj (by simpa only [beq_iff_eq] using List.find?_some hf) hb)

private lemma toPSLGraph_walk_of_natWalk {n : ℕ} (Γ : LabeledReducedGraph n)
    {u v : Icc 1 n} {w : List Letter} (h : natWalk n Γ.aEdge Γ.bEdge u.1 w = some v.1) :
    Γ.toPSLGraph.walk u w = some v := by
  induction w generalizing u with
  | nil => simp only [natWalk, Option.some.injEq] at h; rw [PSLGraph.walk_nil, Subtype.ext h]
  | cons l t ih =>
    simp only [natWalk] at h; rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
    have hx : x ∈ Icc 1 n := by
      cases l with
      | a => exact (Γ.aEdge_mem hs).2
      | b => exact (Γ.bEdge_mem hs).2
      | bInv => exact (Γ.bEdge_mem (by simpa only [beq_iff_eq] using List.find?_some hs)).1
    rw [PSLGraph.walk_cons, (toPSLGraph_step_iff Γ u ⟨x, hx⟩ l).mpr hs, Option.bind_some]
    exact ih ht

private lemma mem_subgroupOfLabeled_of_natWalk {n : ℕ} (Γ : LabeledReducedGraph n)
    (hr : Γ.root = 1) {w : List Letter} (h : natWalk n Γ.aEdge Γ.bEdge 1 w = some 1) :
    evalWord w ∈ subgroupOfLabeled Γ := by
  rw [subgroupOfLabeled_def]; refine evalWord_mem_acceptedSubgroup_of_walk _ _ _ ?_
  rw [show (⟨Γ.root, Γ.root_mem⟩ : Icc 1 n) = ⟨1, hr ▸ Γ.root_mem⟩ from Subtype.ext hr]
  exact toPSLGraph_walk_of_natWalk Γ h

private lemma not_mem_subgroupOfLabeled_of_natWalk {n : ℕ} (Γ : LabeledReducedGraph n)
    (hr : Γ.root = 1) {w : List Letter} (hg : IsGeodesic w) {v : ℕ} (hv : v ∈ Icc 1 n)
    (hne : v ≠ 1) (h : natWalk n Γ.aEdge Γ.bEdge 1 w = some v) :
    evalWord w ∉ subgroupOfLabeled Γ := by
  rw [subgroupOfLabeled_def, mem_acceptedSubgroup_iff, geodesicEquiv_evalWord w hg,
    show (⟨Γ.root, Γ.root_mem⟩ : Icc 1 n) = ⟨1, hr ▸ Γ.root_mem⟩ from Subtype.ext hr,
    toPSLGraph_walk_of_natWalk Γ (v := ⟨v, hv⟩) h, Option.some.injEq]
  exact fun heq ↦ hne (congr_arg Subtype.val heq)

private def invLetterLoc : Letter → Letter | .a => .a | .b => .bInv | .bInv => .b
private def invWordLoc : List Letter → List Letter
  | [] => [] | l :: t => invWordLoc t ++ [invLetterLoc l]

private lemma invWordLoc_eq (w : List Letter) : invWordLoc w = invWord w := by
  induction w with
  | nil => rw [invWordLoc, invWord_nil]
  | cons l t ih => rw [invWordLoc, invWord_cons, ih]; cases l <;> simp [invLetterLoc]

private def reducePush : Letter → List Letter → List Letter
  | .a, .a :: t => t | .b, .bInv :: t => t | .bInv, .b :: t => t
  | .b, .b :: t => .bInv :: t | .bInv, .bInv :: t => .b :: t | l, t => l :: t

private lemma evalWord_reducePush (l : Letter) (t : List Letter) :
    evalWord (reducePush l t) = evalLetter l * evalWord t := by
  have hb2 : genB * genB = genB⁻¹ := by rw [genB_inv, sq]
  have hbi2 : genB⁻¹ * genB⁻¹ = genB := by rw [← mul_inv_rev, ← sq, ← genB_inv, inv_inv]
  have hb1 : genB * genB⁻¹ = 1 := mul_inv_cancel _
  have hb1' : genB⁻¹ * genB = 1 := inv_mul_cancel _
  cases t with
  | nil => cases l <;> simp [reducePush]
  | cons m r =>
    cases l <;> cases m <;>
      simp only [reducePush, evalWord_cons, evalLetter_a, evalLetter_b, evalLetter_bInv,
        ← mul_assoc, genA_mul_self, hb2, hbi2, hb1, hb1', one_mul]

private def reduceWord : List Letter → List Letter
  | [] => [] | l :: t => reducePush l (reduceWord t)

private lemma evalWord_reduceWord (w : List Letter) : evalWord (reduceWord w) = evalWord w := by
  induction w with
  | nil => rfl
  | cons l t ih => rw [reduceWord, evalWord_reducePush, ih, evalWord_cons]

private lemma subgroupOfLabeled_le_of_cycles {n : ℕ} (Γ : LabeledReducedGraph n)
    (hr : Γ.root = 1) (H : Subgroup PSL(2, ℤ))
    (path : ℕ → List Letter) (hpath1 : path 1 = [])
    (S : List (List Letter)) (hS : ∀ w ∈ S, evalWord w ∈ H)
    (hcyc : ∀ u ∈ Icc 1 n, ∀ l ∈ ([Letter.a, .b, .bInv] : List Letter),
      (natStep n Γ.aEdge Γ.bEdge u l).elim true
        (fun v ↦ decide (reduceWord (path u ++ l :: invWordLoc (path v)) ∈ S)) = true) :
    subgroupOfLabeled Γ ≤ H := by
  have hstep_mem : ∀ (u v : Icc 1 n) (l : Letter), Γ.toPSLGraph.step u l = some v →
      evalWord (path u.1 ++ l :: invWord (path v.1)) ∈ H := fun u v l hs ↦ by
    have hmem := hcyc u.1 u.2 l (by cases l <;> simp)
    rw [(toPSLGraph_step_iff Γ u v l).mp hs, Option.elim_some] at hmem
    rw [← invWordLoc_eq, ← evalWord_reduceWord]; exact hS _ (of_decide_eq_true hmem)
  have hwalk_mem : ∀ (w : List Letter) (u v : Icc 1 n), Γ.toPSLGraph.walk u w = some v →
      evalWord (path u.1 ++ w ++ invWord (path v.1)) ∈ H := by
    intro w; induction w with
    | nil => intro u v hw; simp only [PSLGraph.walk_nil, Option.some.injEq] at hw; subst hw; simp
    | cons l t ih =>
      intro u v hw; rw [PSLGraph.walk_cons] at hw
      rcases Option.bind_eq_some_iff.mp hw with ⟨x, hs, ht⟩
      have hmul : evalWord (path u.1 ++ l :: invWord (path x.1)) *
          evalWord (path x.1 ++ t ++ invWord (path v.1)) =
          evalWord (path u.1 ++ (l :: t) ++ invWord (path v.1)) := by
        simp [evalWord_append, evalWord_cons, evalWord_invWord, mul_assoc]
      rw [← hmul]; exact H.mul_mem (hstep_mem u x l hs) (ih x v ht)
  intro g hg; rw [subgroupOfLabeled_def, mem_acceptedSubgroup_iff] at hg
  simpa [hr, hpath1, evalWord_geodesicEquiv] using
    hwalk_mem (geodesicEquiv g).1 ⟨Γ.root, Γ.root_mem⟩ ⟨Γ.root, Γ.root_mem⟩ hg

private lemma step_l3 {Γ : WeakLabeledGraph} {v w : ℕ} (h : CanLambda3 Γ v w) :
    MoveStep Γ (applyLambda3 Γ v w h) := (moveStep_iff _ _).mpr (Or.inl ⟨v, w, h, rfl⟩)
private lemma step_l21 {Γ : WeakLabeledGraph} {v w w' : ℕ} (h : CanLambda21 Γ v w w') :
    MoveStep Γ (applyLambda21 Γ v w w' h) :=
  (moveStep_iff _ _).mpr (Or.inr (Or.inl ⟨v, w, w', h, rfl⟩))
private lemma step_l22 {Γ : WeakLabeledGraph} {v w w' : ℕ} {dir : Bool}
    (h : CanLambda22 Γ v w w' dir) : MoveStep Γ (applyLambda22 Γ v w w' dir h) :=
  (moveStep_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨v, w, w', dir, h, rfl⟩)))
private lemma step_k3 {Γ : WeakLabeledGraph} {v w v' w' : ℕ} (h : CanKappa3 Γ v w v' w') :
    MoveStep Γ (applyKappa3 Γ v w v' w' h) :=
  (moveStep_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, w, v', w', h, rfl⟩))))
private lemma step_exc {Γ Δ : WeakLabeledGraph} (h : ExceptionalMove Γ Δ) :
    MoveStep Γ Δ := (moveStep_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ### 2. Example 2.1(1) & Example 3.5(1): Subgroup $H$ -/

private def exampleHA : ℕ → Option ℕ
  | 1 => some 4 | 4 => some 1 | 2 => some 5 | 5 => some 2 | 3 => some 6 | 6 => some 3 | _ => none
private def exampleHB : ℕ → Option ℕ
  | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => some 5 | 5 => some 6 | 6 => some 4 | _ => none
private def exampleHPath : ℕ → List Letter
  | 1 => [] | 4 => [.a] | 2 => [.b] | 3 => [.bInv] | 5 => [.a, .b] | 6 => [.a, .bInv] | _ => []

/-- Top-left Stallings graph in Figure 1 (Example 2.1): $6$ vertices forming two $b$-triangles
$1 \to 2 \to 3 \to 1$ and $4 \to 5 \to 6 \to 4$ linked by $a$-edges $1-4, 2-5, 3-6$. -/
def exampleHGraph : WeakLabeledGraph :=
  mkWeakGraph 6 (by decide) exampleHA exampleHB exampleHPath
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with | 1|2|3|4|5|6 => omega | 0|_ + 7 => rfl)
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with | 1|2|3|4|5|6 => omega | 0|_ + 7 => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exampleHGraph_verts : exampleHGraph.verts = Icc 1 6 := by rfl
theorem exampleHGraph_aEdge (v : ℕ) : exampleHGraph.aEdge v =
    match v with
    | 1 => some 4 | 4 => some 1 | 2 => some 5 | 5 => some 2 | 3 => some 6 | 6 => some 3
    | _ => none := by rfl
theorem exampleHGraph_bEdge (v : ℕ) : exampleHGraph.bEdge v =
    match v with
    | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => some 5 | 5 => some 6 | 6 => some 4
    | _ => none := by rfl
theorem exampleHGraph_isProperlyLabeled : exampleHGraph.IsProperlyLabeled := by
  rw [isProperlyLabeled_iff, exampleHGraph_verts]; decide
theorem exampleHGraph_combType : exampleHGraph.combType = ⟨6, 3, 0, 0, 0⟩ :=
  combType_eq_of_Icc exampleHGraph_verts (by decide) (by decide) (by decide) (by decide)
theorem exampleHGraph_isSilhouette : IsSilhouette exampleHGraph := by
  rw [isSilhouette_def, exampleHGraph_combType]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Rooted labeled Stallings graph of $H$ (Example 2.1, root vertex $1$). -/
def exampleHReduced : LabeledReducedGraph 6 :=
  weakToReduced exampleHGraph exampleHGraph_verts (by decide)

/-- The subgroup $H = \langle abab^{-1}, babab\rangle \le \mathrm{PSL}_2(\mathbb{Z})$
(Example 2.1, Figure 1). -/
def exampleH : Subgroup PSL(2, ℤ) :=
  Subgroup.closure {genA * genB * genA * genB⁻¹, genB * genA * genB * genA * genB}

theorem exampleH_def :
    exampleH =
      Subgroup.closure {genA * genB * genA * genB⁻¹, genB * genA * genB * genA * genB} := by rfl

/-- **Example 2.1(1)**: the top-left graph of Figure 1 (rooted at $1$) accepts $H$. -/
theorem subgroupOfLabeled_exampleH : subgroupOfLabeled exampleHReduced = exampleH := by
  let g1 : PSL(2, ℤ) := genA * genB * genA * genB⁻¹
  let g2 : PSL(2, ℤ) := genB * genA * genB * genA * genB
  have hg1 : g1 ∈ exampleH := Subgroup.subset_closure (by simp [g1])
  have hg2 : g2 ∈ exampleH := Subgroup.subset_closure (by simp [g2])
  let w1 : List Letter := [.a, .b, .a, .bInv]
  let w12 : List Letter := [.a, .bInv, .a, .b]
  have hw1 : evalWord w1 = g1 := by simp [w1, g1, mul_assoc]
  have hw12 : evalWord w12 = g1 * g2 := by
    have h := evalWord_reduceWord (w1 ++ [.b, .a, .b, .a, .b])
    have hr : reduceWord (w1 ++ [.b, .a, .b, .a, .b]) = w12 := by rfl
    rw [hr, evalWord_append] at h; simpa [w1, g1, g2, mul_assoc] using h
  apply le_antisymm
  · refine subgroupOfLabeled_le_of_cycles exampleHReduced rfl exampleH exampleHPath rfl
      [[], w1, invWordLoc w1, w12, invWordLoc w12] ?_ (by decide)
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · rw [evalWord_nil]; exact exampleH.one_mem
    · rwa [hw1]
    · rw [invWordLoc_eq, evalWord_invWord, hw1]; exact exampleH.inv_mem hg1
    · rw [hw12]; exact exampleH.mul_mem hg1 hg2
    · rw [invWordLoc_eq, evalWord_invWord, hw12]; exact exampleH.inv_mem (exampleH.mul_mem hg1 hg2)
  · rw [exampleH_def, Subgroup.closure_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [show (genA * genB * genA * genB⁻¹ : PSL(2, ℤ)) = evalWord w1 from hw1.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleHReduced rfl (w := w1) (by decide)
    · simpa [mul_assoc] using
        mem_subgroupOfLabeled_of_natWalk exampleHReduced rfl (w := [.b, .a, .b, .a, .b]) (by decide)

/-- **Example 3.5(1)**: the Stallings graph of $H$ is equal to its own silhouette. -/
theorem silh_exampleHGraph : silh exampleHGraph = exampleHGraph := by
  have hnf : IsNormalForm exampleHGraph :=
    (isNormalForm_iff_silhouette exampleHGraph).mpr
      (Or.inr (Or.inr ⟨exampleHGraph_isSilhouette, by rw [exampleHGraph_verts]; decide⟩))
  rw [silh_def, silhRaw_eq_self_of_isNormalForm hnf,
    norm_eq_self_of_isProperlyLabeled exampleHGraph_isProperlyLabeled]

/-! ### 3. Example 2.1(2) & Example 3.5(2): Subgroup $K$ -/

private def exampleKA : ℕ → Option ℕ
  | 1 => some 4 | 4 => some 1 | 5 => some 3 | 3 => some 5 | 2 => some 6 | 6 => some 2 | _ => none
private def exampleKB : ℕ → Option ℕ
  | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => some 5 | 6 => some 6 | _ => none
private def exampleKPath : ℕ → List Letter
  | 1 => [] | 4 => [.a] | 2 => [.b] | 3 => [.bInv] | 5 => [.a, .b] | 6 => [.b, .a] | _ => []

/-- Top-right Stallings graph in Figure 1 (Example 2.1): $6$ vertices with $b$-triangle
$1 \to 2 \to 3 \to 1$, isolated $b$-edge $4 \to 5$, $b$-loop $6 \to 6$, and $a$-edges
$1-4, 5-3, 2-6$. -/
def exampleKGraph : WeakLabeledGraph :=
  mkWeakGraph 6 (by decide) exampleKA exampleKB exampleKPath
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with | 1|2|3|4|5|6 => omega | 0|_ + 7 => rfl)
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with | 1|2|3|4|5|6 => omega | 0|_ + 7 => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exampleKGraph_verts : exampleKGraph.verts = Icc 1 6 := by rfl
theorem exampleKGraph_aEdge (v : ℕ) : exampleKGraph.aEdge v =
    match v with
    | 1 => some 4 | 4 => some 1 | 5 => some 3 | 3 => some 5 | 2 => some 6 | 6 => some 2
    | _ => none := by rfl
theorem exampleKGraph_bEdge (v : ℕ) : exampleKGraph.bEdge v =
    match v with
    | 1 => some 2 | 2 => some 3 | 3 => some 1 | 4 => some 5 | 6 => some 6 | _ => none := by rfl
theorem exampleKGraph_isProperlyLabeled : exampleKGraph.IsProperlyLabeled := by
  rw [isProperlyLabeled_iff, exampleKGraph_verts]; decide
theorem exampleKGraph_combType : exampleKGraph.combType = ⟨6, 3, 1, 0, 1⟩ :=
  combType_eq_of_Icc exampleKGraph_verts (by decide) (by decide) (by decide) (by decide)

/-- Rooted labeled Stallings graph of $K$ (Example 2.1, root vertex $1$). -/
def exampleKReduced : LabeledReducedGraph 6 :=
  weakToReduced exampleKGraph exampleKGraph_verts (by decide)

/-- The subgroup $K = \langle abab, b^{ab^{-1}}\rangle \le \mathrm{PSL}_2(\mathbb{Z})$
(Example 2.1, Figure 1), where $g^h = h^{-1}gh$. -/
def exampleK : Subgroup PSL(2, ℤ) :=
  Subgroup.closure {genA * genB * genA * genB, (genA * genB⁻¹)⁻¹ * genB * (genA * genB⁻¹)}

theorem exampleK_def :
    exampleK = Subgroup.closure
      {genA * genB * genA * genB, (genA * genB⁻¹)⁻¹ * genB * (genA * genB⁻¹)} := by rfl

/-- **Example 2.1(2)**: the top-right graph of Figure 1 (rooted at $1$) accepts $K$. -/
theorem subgroupOfLabeled_exampleK : subgroupOfLabeled exampleKReduced = exampleK := by
  let k1 : PSL(2, ℤ) := genA * genB * genA * genB
  let k2 : PSL(2, ℤ) := (genA * genB⁻¹)⁻¹ * genB * (genA * genB⁻¹)
  have hk1 : k1 ∈ exampleK := Subgroup.subset_closure (by simp [k1])
  have hk2 : k2 ∈ exampleK := Subgroup.subset_closure (by simp [k2])
  let w1 : List Letter := [.a, .b, .a, .b]
  let w2 : List Letter := [.b, .a, .b, .a, .bInv]
  have hw1 : evalWord w1 = k1 := by simp [w1, k1, mul_assoc]
  have hw2 : evalWord w2 = k2 := by simp [w2, k2, mul_inv_rev, mul_assoc]
  apply le_antisymm
  · refine subgroupOfLabeled_le_of_cycles exampleKReduced rfl exampleK exampleKPath rfl
      [[], w1, invWordLoc w1, w2, invWordLoc w2] ?_ (by decide)
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · rw [evalWord_nil]; exact exampleK.one_mem
    · rwa [hw1]
    · rw [invWordLoc_eq, evalWord_invWord, hw1]; exact exampleK.inv_mem hk1
    · rwa [hw2]
    · rw [invWordLoc_eq, evalWord_invWord, hw2]; exact exampleK.inv_mem hk2
  · rw [exampleK_def, Subgroup.closure_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [show (genA * genB * genA * genB : PSL(2, ℤ)) = evalWord w1 from hw1.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleKReduced rfl (w := w1) (by decide)
    · rw [show ((genA * genB⁻¹)⁻¹ * genB * (genA * genB⁻¹) : PSL(2, ℤ)) =
          evalWord w2 from hw2.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleKReduced rfl (w := w2) (by decide)

/-- **Example 3.5(2)**: the silhouette of the Stallings graph of $K$ is $\Delta_2$. -/
theorem silh_exampleKGraph : silh exampleKGraph = delta2 := by
  have h1 : CanLambda3 exampleKGraph 6 2 := by rw [canLambda3_def]; decide
  set K1 := applyLambda3 exampleKGraph 6 2 h1
  have h2 : CanLambda21 K1 2 1 3 := by
    rw [canLambda21_def]
    simp only [K1, applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set K2 := applyLambda21 K1 2 1 3 h2
  have h3 : CanKappa3 K2 4 5 1 3 := by
    rw [canKappa3_def]
    simp only [K2, K1, applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set K3 := applyKappa3 K2 4 5 1 3 h3
  have hct3 : K3.combType = ⟨2, 1, 1, 0, 0⟩ := by
    rw [applyKappa3_combType, applyLambda21_combType, applyLambda3_combType, exampleKGraph_combType]
    ext <;> simp
  have hne3 : K3 ≠ delta2 := fun h ↦ by
    have hv := congr_arg WeakLabeledGraph.verts h
    have hK3v : K3.verts = {1, 3} := by
      simp only [K3, K2, K1, applyKappa3_verts, applyLambda21_verts, applyLambda3_verts]; decide
    rw [hK3v, delta2_verts] at hv; exact absurd hv (by decide)
  have hrtg : Relation.ReflTransGen MoveStep exampleKGraph delta2 :=
    (Relation.ReflTransGen.single (step_l3 h1)).tail (step_l21 h2) |>.tail
      (step_k3 h3) |>.tail (step_exc (ExceptionalMove.delta2 hct3 hne3))
  rw [silh_of_reflTransGen hrtg, (silh_eq_delta2_iff delta2).mpr
    (silhRaw_eq_self_of_isNormalForm
      ((isNormalForm_iff_silhouette delta2).mpr (Or.inr (Or.inl rfl))))]

/-! ### 4. Example 2.1(3) & Example 3.5(3): Subgroup $L$ -/

private def exampleLA : ℕ → Option ℕ
  | 1 => some 2 | 2 => some 1 | 3 => some 15 | 15 => some 3 | 16 => some 17 | 17 => some 16
  | 12 => some 14 | 14 => some 12 | 11 => some 4 | 4 => some 11 | 6 => some 5 | 5 => some 6
  | 8 => some 9 | 9 => some 8 | 10 => some 13 | 13 => some 10 | 7 => some 7 | 18 => some 18
  | _ => none
private def exampleLB : ℕ → Option ℕ
  | 2 => some 3 | 3 => some 10 | 10 => some 2 | 14 => some 17 | 17 => some 18 | 18 => some 14
  | 11 => some 12 | 12 => some 13 | 13 => some 11 | 1 => some 4 | 4 => some 5 | 5 => some 1
  | 6 => some 8 | 8 => some 7 | 7 => some 6 | 15 => some 16 | 9 => some 9 | _ => none
private def exampleLPath : ℕ → List Letter
  | 1 => [] | 2 => [.a] | 4 => [.b] | 5 => [.bInv] | 3 => [.a, .b] | 10 => [.a, .bInv]
  | 11 => [.b, .a] | 6 => [.bInv, .a] | 15 => [.a, .b, .a] | 13 => [.a, .bInv, .a]
  | 12 => [.b, .a, .b] | 8 => [.bInv, .a, .b] | 7 => [.bInv, .a, .bInv]
  | 16 => [.a, .b, .a, .b] | 14 => [.b, .a, .b, .a] | 9 => [.bInv, .a, .b, .a]
  | 17 => [.a, .b, .a, .b, .a] | 18 => [.a, .b, .a, .b, .a, .b] | _ => []

/-- Bottom Stallings graph in Figure 1 (Example 2.1): $18$ vertices with combinatorial type
$(18, 8, 1, 2, 1)$. -/
def exampleLGraph : WeakLabeledGraph :=
  mkWeakGraph 18 (by decide) exampleLA exampleLB exampleLPath
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with
      | 1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18 => omega | 0|_ + 19 => rfl)
    (fun u hu ↦ by rw [mem_Icc] at hu; match u with
      | 1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18 => omega | 0|_ + 19 => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exampleLGraph_verts : exampleLGraph.verts = Icc 1 18 := by rfl
theorem exampleLGraph_aEdge (v : ℕ) : exampleLGraph.aEdge v =
    match v with
    | 1 => some 2 | 2 => some 1 | 3 => some 15 | 15 => some 3 | 16 => some 17 | 17 => some 16
    | 12 => some 14 | 14 => some 12 | 11 => some 4 | 4 => some 11 | 6 => some 5 | 5 => some 6
    | 8 => some 9 | 9 => some 8 | 10 => some 13 | 13 => some 10 | 7 => some 7 | 18 => some 18
    | _ => none := by rfl
theorem exampleLGraph_bEdge (v : ℕ) : exampleLGraph.bEdge v =
    match v with
    | 2 => some 3 | 3 => some 10 | 10 => some 2 | 14 => some 17 | 17 => some 18 | 18 => some 14
    | 11 => some 12 | 12 => some 13 | 13 => some 11 | 1 => some 4 | 4 => some 5 | 5 => some 1
    | 6 => some 8 | 8 => some 7 | 7 => some 6 | 15 => some 16 | 9 => some 9 | _ => none := by rfl
theorem exampleLGraph_isProperlyLabeled : exampleLGraph.IsProperlyLabeled := by
  rw [isProperlyLabeled_iff, exampleLGraph_verts]; decide
theorem exampleLGraph_combType : exampleLGraph.combType = ⟨18, 8, 1, 2, 1⟩ :=
  combType_eq_of_Icc exampleLGraph_verts (by decide) (by decide) (by decide) (by decide)

/-- Rooted labeled Stallings graph of $L$ (Example 2.1, root vertex $1$). -/
def exampleLReduced : LabeledReducedGraph 18 :=
  weakToReduced exampleLGraph exampleLGraph_verts (by decide)

/-- The subgroup $L = \langle b^{ab^{-1}ab}, a^{bab}, a^{(ab)^{-3}}, ab^{-1}abab^{-1},
(ab)^2(ab^{-1})^3 \rangle \le \mathrm{PSL}_2(\mathbb{Z})$ accepted by the bottom graph of
Figure 1 (Example 2.1, with the conjugating exponent of the third generator corrected from
$(ab)^3$ to $(ab)^{-3}$ under $g^h = h^{-1}gh$). -/
def exampleL : Subgroup PSL(2, ℤ) :=
  Subgroup.closure
    { (genA * genB⁻¹ * genA * genB)⁻¹ * genB * (genA * genB⁻¹ * genA * genB),
      (genB * genA * genB)⁻¹ * genA * (genB * genA * genB),
      (genA * genB) ^ 3 * genA * ((genA * genB) ^ 3)⁻¹,
      genA * genB⁻¹ * genA * genB * genA * genB⁻¹,
      (genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3 }

theorem exampleL_def :
    exampleL = Subgroup.closure
      { (genA * genB⁻¹ * genA * genB)⁻¹ * genB * (genA * genB⁻¹ * genA * genB),
        (genB * genA * genB)⁻¹ * genA * (genB * genA * genB),
        (genA * genB) ^ 3 * genA * ((genA * genB) ^ 3)⁻¹,
        genA * genB⁻¹ * genA * genB * genA * genB⁻¹,
        (genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3 } := by rfl

/-- The literal subgroup $L$ printed in the caption of Figure 1 of `arXiv:2310.18923`, with
third generator $a^{(ab)^3} = ((ab)^3)^{-1} a (ab)^3$. -/
def exampleLPaper : Subgroup PSL(2, ℤ) :=
  Subgroup.closure
    { (genA * genB⁻¹ * genA * genB)⁻¹ * genB * (genA * genB⁻¹ * genA * genB),
      (genB * genA * genB)⁻¹ * genA * (genB * genA * genB),
      ((genA * genB) ^ 3)⁻¹ * genA * (genA * genB) ^ 3,
      genA * genB⁻¹ * genA * genB * genA * genB⁻¹,
      (genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3 }

theorem exampleLPaper_def :
    exampleLPaper = Subgroup.closure
      { (genA * genB⁻¹ * genA * genB)⁻¹ * genB * (genA * genB⁻¹ * genA * genB),
        (genB * genA * genB)⁻¹ * genA * (genB * genA * genB),
        ((genA * genB) ^ 3)⁻¹ * genA * (genA * genB) ^ 3,
        genA * genB⁻¹ * genA * genB * genA * genB⁻¹,
        (genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3 } := by rfl

/-- Counterexample for the caption of Figure 1 in `arXiv:2310.18923`: under the stated convention
$g^h = h^{-1}gh$, the geodesic word for $a^{(ab)^3} = b^{-1}ab^{-1}ab^{-1}ababab$ walks from root
$1$ to vertex $6 \neq 1$ in the bottom graph of Figure 1, so $a^{(ab)^3}$ does not belong to the
subgroup accepted by that graph. -/
theorem exampleLPaper_gen3_not_mem :
    ((genA * genB) ^ 3)⁻¹ * genA * (genA * genB) ^ 3 ∉ subgroupOfLabeled exampleLReduced := by
  let w : List Letter := [.bInv, .a, .bInv, .a, .bInv, .a, .b, .a, .b, .a, .b]
  have hev : evalWord w = ((genA * genB) ^ 3)⁻¹ * genA * (genA * genB) ^ 3 := by
    let p : List Letter := [.a, .b, .a, .b, .a, .b]
    have h := evalWord_reduceWord (invWordLoc p ++ [.a] ++ p)
    have hr : reduceWord (invWordLoc p ++ [.a] ++ p) = w := by rfl
    rw [hr, evalWord_append, evalWord_append, invWordLoc_eq, evalWord_invWord] at h
    simpa [p, pow_succ, mul_assoc] using h
  rw [← hev]
  exact not_mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl
    (by simp [w, isGeodesic_cons_cons]) (by decide : 6 ∈ Icc 1 18) (by decide) (by decide)

/-- Consequently, the literal subgroup `exampleLPaper` printed in the caption of Figure 1 is not
equal to the subgroup accepted by the bottom graph of Figure 1. -/
theorem exampleLPaper_ne_subgroupOfLabeled :
    exampleLPaper ≠ subgroupOfLabeled exampleLReduced := fun h ↦
  exampleLPaper_gen3_not_mem (h ▸ Subgroup.subset_closure (by simp : _ ∈ _))

/-- **Example 2.1(3)** (repaired third generator $a^{(ab)^{-3}}$): the bottom graph of Figure 1
(rooted at $1$) accepts `exampleL`. -/
theorem subgroupOfLabeled_exampleL : subgroupOfLabeled exampleLReduced = exampleL := by
  let l1 : PSL(2, ℤ) := (genA * genB⁻¹ * genA * genB)⁻¹ * genB * (genA * genB⁻¹ * genA * genB)
  let l2 : PSL(2, ℤ) := (genB * genA * genB)⁻¹ * genA * (genB * genA * genB)
  let l3 : PSL(2, ℤ) := (genA * genB) ^ 3 * genA * ((genA * genB) ^ 3)⁻¹
  let l4 : PSL(2, ℤ) := genA * genB⁻¹ * genA * genB * genA * genB⁻¹
  let l5 : PSL(2, ℤ) := (genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3
  have hl1 : l1 ∈ exampleL := Subgroup.subset_closure (by simp [l1])
  have hl2 : l2 ∈ exampleL := Subgroup.subset_closure (by simp [l2])
  have hl3 : l3 ∈ exampleL := Subgroup.subset_closure (by simp [l3])
  have hl4 : l4 ∈ exampleL := Subgroup.subset_closure (by simp [l4])
  have hl5 : l5 ∈ exampleL := Subgroup.subset_closure (by simp [l5])
  let w1 : List Letter := [.bInv, .a, .b, .a, .b, .a, .bInv, .a, .b]
  let w2 : List Letter := [.bInv, .a, .bInv, .a, .b, .a, .b]
  let w3 : List Letter := [.a, .b, .a, .b, .a, .b, .a, .bInv, .a, .bInv, .a, .bInv, .a]
  let w4 : List Letter := [.a, .bInv, .a, .b, .a, .bInv]
  let w5 : List Letter := [.a, .b, .a, .b, .a, .bInv, .a, .bInv, .a, .bInv]
  have hw1 : evalWord w1 = l1 := by simp [w1, l1, mul_inv_rev, mul_assoc]
  have hw2 : evalWord w2 = l2 := by simp [w2, l2, mul_inv_rev, mul_assoc]
  have hw3 : evalWord w3 = l3 := by
    let p : List Letter := [.a, .b, .a, .b, .a, .b]
    have h := evalWord_reduceWord (p ++ [.a] ++ invWordLoc p)
    have hr : reduceWord (p ++ [.a] ++ invWordLoc p) = w3 := by rfl
    rw [hr, evalWord_append, evalWord_append, invWordLoc_eq, evalWord_invWord] at h
    simpa [p, l3, pow_succ, mul_assoc] using h
  have hw4 : evalWord w4 = l4 := by simp [w4, l4, mul_assoc]
  have hw5 : evalWord w5 = l5 := by simp [w5, l5, pow_succ, mul_assoc]
  apply le_antisymm
  · refine subgroupOfLabeled_le_of_cycles exampleLReduced rfl exampleL exampleLPath rfl
      [[], w1, invWordLoc w1, w2, w3, w4, invWordLoc w4, w5, invWordLoc w5] ?_ (by decide)
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [evalWord_nil]; exact exampleL.one_mem
    · rwa [hw1]
    · rw [invWordLoc_eq, evalWord_invWord, hw1]; exact exampleL.inv_mem hl1
    · rwa [hw2]
    · rwa [hw3]
    · rwa [hw4]
    · rw [invWordLoc_eq, evalWord_invWord, hw4]; exact exampleL.inv_mem hl4
    · rwa [hw5]
    · rw [invWordLoc_eq, evalWord_invWord, hw5]; exact exampleL.inv_mem hl5
  · rw [exampleL_def, Subgroup.closure_le]; intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [show ((genA * genB⁻¹ * genA * genB)⁻¹ * genB *
          (genA * genB⁻¹ * genA * genB) : PSL(2, ℤ)) = evalWord w1 from hw1.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl (w := w1) (by decide)
    · rw [show ((genB * genA * genB)⁻¹ * genA * (genB * genA * genB) : PSL(2, ℤ)) =
          evalWord w2 from hw2.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl (w := w2) (by decide)
    · rw [show ((genA * genB) ^ 3 * genA * ((genA * genB) ^ 3)⁻¹ : PSL(2, ℤ)) =
          evalWord w3 from hw3.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl (w := w3) (by decide)
    · rw [show (genA * genB⁻¹ * genA * genB * genA * genB⁻¹ : PSL(2, ℤ)) =
          evalWord w4 from hw4.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl (w := w4) (by decide)
    · rw [show ((genA * genB) ^ 2 * (genA * genB⁻¹) ^ 3 : PSL(2, ℤ)) =
          evalWord w5 from hw5.symm]
      exact mem_subgroupOfLabeled_of_natWalk exampleLReduced rfl (w := w5) (by decide)

/-- **Example 3.5(3)**: the silhouette of the Stallings graph of $L$ is the Stallings graph of
$H$. -/
theorem silh_exampleLGraph : silh exampleLGraph = exampleHGraph := by
  have h1 : CanLambda3 exampleLGraph 9 8 := by rw [canLambda3_def]; decide
  set L1 := applyLambda3 exampleLGraph 9 8 h1
  have h2 : CanLambda21 L1 7 8 6 := by
    rw [canLambda21_def]
    simp only [L1, applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L2 := applyLambda21 L1 7 8 6 h2
  have h3 : CanLambda22 L2 8 6 5 false := by
    rw [canLambda22_def]
    simp only [L2, L1, applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L3 := applyLambda22 L2 8 6 5 false h3
  have h4 : CanLambda21 L3 5 4 1 := by
    rw [canLambda21_def]
    simp only [L3, L2, L1, applyLambda22_verts, applyLambda22_aEdge, applyLambda22_bEdge,
      applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L4 := applyLambda21 L3 5 4 1 h4
  have h5 : CanKappa3 L4 1 4 2 11 := by
    rw [canKappa3_def]
    simp only [L4, L3, L2, L1, applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda22_verts, applyLambda22_aEdge, applyLambda22_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L5 := applyKappa3 L4 1 4 2 11 h5
  have h6 : CanLambda21 L5 18 17 14 := by
    rw [canLambda21_def]
    simp only [L5, L4, L3, L2, L1, applyKappa3_verts, applyKappa3_aEdge, applyKappa3_bEdge,
      applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda22_verts, applyLambda22_aEdge, applyLambda22_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L6 := applyLambda21 L5 18 17 14 h6
  have h7 : CanKappa3 L6 15 16 3 17 := by
    rw [canKappa3_def]
    simp only [L6, L5, L4, L3, L2, L1, applyLambda21_verts, applyLambda21_aEdge,
      applyLambda21_bEdge,
      applyKappa3_verts, applyKappa3_aEdge, applyKappa3_bEdge,
      applyLambda22_verts, applyLambda22_aEdge, applyLambda22_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L7 := applyKappa3 L6 15 16 3 17 h7
  have h8 : CanKappa3 L7 14 17 12 3 := by
    rw [canKappa3_def]
    simp only [L7, L6, L5, L4, L3, L2, L1, applyKappa3_verts, applyKappa3_aEdge, applyKappa3_bEdge,
      applyLambda21_verts, applyLambda21_aEdge, applyLambda21_bEdge,
      applyLambda22_verts, applyLambda22_aEdge, applyLambda22_bEdge,
      applyLambda3_verts, applyLambda3_aEdge, applyLambda3_bEdge]; decide
  set L8 := applyKappa3 L7 14 17 12 3 h8
  have hrtg : Relation.ReflTransGen MoveStep exampleLGraph L8 :=
    (Relation.ReflTransGen.single (step_l3 h1)).tail (step_l21 h2) |>.tail
      (step_l22 h3) |>.tail (step_l21 h4) |>.tail (step_k3 h5) |>.tail
      (step_l21 h6) |>.tail (step_k3 h7) |>.tail (step_k3 h8)
  have hct8 : L8.combType = ⟨6, 3, 0, 0, 0⟩ := by
    rw [applyKappa3_combType, applyKappa3_combType, applyLambda21_combType, applyKappa3_combType,
      applyLambda21_combType, applyLambda22_combType, applyLambda21_combType, applyLambda3_combType,
      exampleLGraph_combType]
    ext <;> simp
  have hv8 : L8.verts = {2, 3, 10, 11, 12, 13} := by
    simp only [L8, L7, L6, L5, L4, L3, L2, L1, applyKappa3_verts, applyLambda21_verts,
      applyLambda22_verts, applyLambda3_verts]; decide
  have hnf8 : IsNormalForm L8 := (isNormalForm_iff_silhouette L8).mpr
    (Or.inr (Or.inr ⟨(isSilhouette_def L8).mpr (Or.inr (Or.inr (by rw [hct8]; decide))),
      by simp only [hv8]; decide⟩))
  rw [silh_def, silhRaw_eq_of_normalForm hrtg hnf8]
  have hcard : L8.verts.card = 6 := by simp only [hv8]; decide
  let f : ℕ → ℕ | 1 => 2 | 2 => 3 | 3 => 10 | 4 => 11 | 5 => 12 | 6 => 13 | _ => 2
  have hf_mem : ∀ y ∈ Icc 1 6, f y ∈ L8.verts := by simp only [hv8]; decide
  have hf_norm : ∀ y ∈ Icc 1 6, normMap L8.verts (f y) = y := by
    simp only [normMap_def, hv8]; decide
  have hf_a : ∀ y ∈ Icc 1 6, L8.aEdge (f y) = (exampleHGraph.aEdge y).map f := by
    simp only [L8, L7, L6, L5, L4, L3, L2, L1, applyKappa3_aEdge, applyLambda21_aEdge,
      applyLambda22_aEdge, applyLambda3_aEdge]; decide
  have hf_b : ∀ y ∈ Icc 1 6, L8.bEdge (f y) = (exampleHGraph.bEdge y).map f := by
    simp only [L8, L7, L6, L5, L4, L3, L2, L1, applyKappa3_bEdge, applyLambda21_bEdge,
      applyLambda22_bEdge, applyLambda3_bEdge]; decide
  apply WeakLabeledGraph.ext_on_verts (by rw [norm_verts, hcard, exampleHGraph_verts])
  · intro y hy; rw [norm_verts, hcard] at hy; conv_lhs => rw [← hf_norm y hy]
    rw [L8.norm_aEdge (hf_mem y hy), hf_a y hy, Option.map_map]
    cases ha : exampleHGraph.aEdge y with
    | none => rfl | some z => simp [hf_norm z (exampleHGraph.aEdge_mem ha).2]
  · intro y hy; rw [norm_verts, hcard] at hy; conv_lhs => rw [← hf_norm y hy]
    rw [L8.norm_bEdge (hf_mem y hy), hf_b y hy, Option.map_map]
    cases hb : exampleHGraph.bEdge y with
    | none => rfl | some z => simp [hf_norm z (exampleHGraph.bEdge_mem hb).2]

end

end Papers.arxiv_2310_18923
