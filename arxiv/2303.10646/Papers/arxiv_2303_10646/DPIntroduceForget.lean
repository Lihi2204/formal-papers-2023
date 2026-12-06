module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.DPJoin

/-!
# Dynamic Programming Transitions for Introduce and Forget Nodes
(`arXiv:2303.10646`, Sections 3.2.3 & 3.2.4)

This module formalizes Sections 3.2.3 (`compatible_introduce`, `resolved_outside`,
`join_node1`–`join_node5`, `node_introduce_main`) and 3.2.4 (`compatible_forget`,
`resolved_outside2`, `calcul_forget1`, `calcul_forget2`, `node_forget_main`) of
Bousquet–Deschamps–Parreau (`arXiv:2303.10646`), with the sharp repairs documented in `README.md`:

- **Introduce nodes**: `projTrace`, **Lemma `resolved_outside`** (`resolvesVec_introduce_iff`),
  repaired decidable `IntroCompat1` / `IntroCompat2`, **Lemmas `join_node1`–`join_node5`**, and
  **Lemma `node_introduce_main`** (`emdDim_introduce_eq`).
- **Forget nodes**: `forgetExtendOuter`, **Lemma `resolved_outside2`**
  (`resolvesVec_forget_iff`, for valid traces), repaired decidable `ForgetCompat`, **Lemmas
  `calcul_forget1`–`calcul_forget2`**, and **Lemma `node_forget_main`** (`emdDim_forget_eq`).
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

private noncomputable def childResolvedPairs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c : NiceCliqueTree V) (S : Finset V) :
    Finset ((c.bag → Fin 4) × (c.bag → Fin 5)) := by
  classical
  exact Finset.univ.filter fun pq ↦
    (∃ x ∈ c.subtreeVerts, distToSet G x (c.bag : Set V) ≤ 2 ∧ distVec G c.bag x = toNat4 pq.1) ∧
    (∃ y ∉ c.subtreeVerts,
      distToSet G y (c.bag : Set V) ≤ vecMin (toNat4 pq.1) + 1 ∧
      distVec G c.bag y = toNat5 pq.2) ∧
    (∀ x ∈ c.subtreeVerts, distVec G c.bag x = toNat4 pq.1 →
      ∀ y ∉ c.subtreeVerts, distVec G c.bag y = toNat5 pq.2 → SetResolves G (S : Set V) x y)

private lemma mem_childResolvedPairs_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {c : NiceCliqueTree V} {S : Finset V} {pq : (c.bag → Fin 4) × (c.bag → Fin 5)} :
    pq ∈ childResolvedPairs G c S ↔
      (∃ x ∈ c.subtreeVerts, distToSet G x (c.bag : Set V) ≤ 2 ∧
        distVec G c.bag x = toNat4 pq.1) ∧
      (∃ y ∉ c.subtreeVerts,
        distToSet G y (c.bag : Set V) ≤ vecMin (toNat4 pq.1) + 1 ∧
        distVec G c.bag y = toNat5 pq.2) ∧
      (∀ x ∈ c.subtreeVerts, distVec G c.bag x = toNat4 pq.1 →
        ∀ y ∉ c.subtreeVerts, distVec G c.bag y = toNat5 pq.2 → SetResolves G (S : Set V) x y) := by
  classical
  simp [childResolvedPairs]

/-! ### Introduce node (`arXiv:2303.10646`, Section 3.2.3, `main.tex:537-673`) -/

section IntroduceDP

variable {V : Type*} [DecidableEq V]

/-- Projection of a trace vector `r` on `insert v c.bag` to a valid trace vector on `c.bag`:
if `r` has a `false` coordinate inside `c.bag`, restrict `r` to `c.bag`; otherwise (when
`r = (1,…,1,0)`), project to the all-zeros trace `fun _ ↦ false`. -/
@[expose, nolint defsWithUnderscore]
def projTrace (v : V) (c : NiceCliqueTree V)
    (r : ↥(insert v c.bag) → Bool) : c.bag → Bool :=
  if ∃ u : c.bag, r ⟨u.1, Finset.mem_insert_of_mem u.2⟩ = false then
    restrictVec (Finset.subset_insert v c.bag) r
  else
    fun _ ↦ false

theorem isValidTrace_projTrace (v : V) {c : NiceCliqueTree V} (hc : c.bag.Nonempty)
    (r : ↥(insert v c.bag) → Bool) : IsValidTrace (projTrace v c r) := by
  unfold projTrace
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact ⟨u, hu⟩
  · obtain ⟨u, hu⟩ := hc
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Distance and trace formulas for a vertex `x ∈ c.subtreeVerts` at an introduce node
`NiceCliqueTree.introduce v c`. -/
private lemma introduce_child_dist_v {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {x : V} (hx : x ∈ c.subtreeVerts) :
    G.dist x v = distToSet G x (c.bag : Set V) + 1 ∧
      distToSet G x ((insert v c.bag : Finset V) : Set V) = distToSet G x (c.bag : Set V) := by
  have hSpec_c := hSpec.introduce_child
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  have hdv : G.dist x v = distToSet G x (c.bag : Set V) + 1 := by
    have hsep : Separates G (c.bag : Set V) x v := hSpec_c.separates_of_mem_notMem hx hv_not
    obtain ⟨u, huK, hsum⟩ := exists_mem_dist_add_dist_eq hG hsep
    have huv : G.dist u v = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj u (Finset.mem_coe.mp huK)).symm
    have hlo : distToSet G x (c.bag : Set V) + 1 ≤ G.dist x v := by
      have := distToSet_le (G := G) (x := x) huK; omega
    obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
      (Finset.coe_nonempty.mpr hc_ne)
    have hwv : G.dist w v = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj w (Finset.mem_coe.mp hwK)).symm
    have htri : G.dist x v ≤ G.dist x w + G.dist w v := hG.dist_triangle
    omega
  refine ⟨hdv, le_antisymm ?_ ?_⟩
  · obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
      (Finset.coe_nonempty.mpr hc_ne)
    rw [← hweq]
    exact distToSet_le (G := G) (x := x)
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (b := v) (Finset.mem_coe.mp hwK)))
  · refine le_distToSet (by simp) ?_
    intro u hu
    rw [Finset.mem_coe, Finset.mem_insert] at hu
    rcases hu with rfl | huK
    · rw [hdv]; omega
    · exact distToSet_le (Finset.mem_coe.mpr huK)

private lemma introduce_child_traceVec {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {s : V} (hs : s ∈ c.subtreeVerts) :
    traceVec G (insert v c.bag) s = extendVec (traceVec G c.bag s) v true := by
  have hv_not_bag : v ∉ c.bag := fun h ↦ hSpec.1.1 (c.bag_subset_subtreeVerts h)
  obtain ⟨hdv, hdset⟩ := introduce_child_dist_v hG hSpec hs
  ext ⟨u, hu⟩
  by_cases huK : u ∈ c.bag
  · simp only [traceVec_apply, extendVec_apply, huK, ↓reduceDIte, hdset]
  · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
    subst huv
    simp only [traceVec_apply, extendVec_apply, hv_not_bag, ↓reduceDIte, hdset, hdv]
    simp

private lemma introduce_self_traceVec {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c)) :
    traceVec G (insert v c.bag) v = extendVec (fun _ ↦ true) v false := by
  have hv_not_bag : v ∉ c.bag := fun h ↦ hSpec.1.1 (c.bag_subset_subtreeVerts h)
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  have h0 : distToSet G v ((insert v c.bag : Finset V) : Set V) = 0 :=
    (distToSet_eq_zero_iff hG (by simp)).mpr (by simp)
  ext ⟨u, hu⟩
  by_cases huK : u ∈ c.bag
  · simp only [traceVec_apply, extendVec_apply, huK, ↓reduceDIte, h0,
      G.dist_eq_one_iff_adj.mpr (hv_adj u huK)]
    decide
  · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
    subst huv
    simp only [traceVec_apply, extendVec_apply, hv_not_bag, ↓reduceDIte, h0, G.dist_self]
    decide

private lemma introduce_self_distVec {G : SimpleGraph V} {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c)) :
    distVec G (insert v c.bag) v = extendVec (fun _ ↦ 1) v 0 := by
  have hv_not_bag : v ∉ c.bag := fun h ↦ hSpec.1.1 (c.bag_subset_subtreeVerts h)
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  ext ⟨u, hu⟩
  by_cases huK : u ∈ c.bag
  · simp only [distVec_apply, extendVec_apply, huK, ↓reduceDIte,
      G.dist_eq_one_iff_adj.mpr (hv_adj u huK)]
  · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
    subst huv
    simp only [distVec_apply, extendVec_apply, hv_not_bag, ↓reduceDIte, G.dist_self]

/-- **Lemma `resolved_outside` (`arXiv:2303.10646`, `main.tex:565-579`, using `projTrace`)**:
for any valid trace `r` on `insert v c.bag` and any `x, y ∈ c.subtreeVerts`, `r` resolves `(x, y)`
on `insert v c.bag` iff `projTrace v c r` resolves `(x, y)` on `c.bag`. -/
theorem resolvesVec_introduce_iff {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {r : ↥(insert v c.bag) → Bool} (hr : IsValidTrace r)
    {x y : V} (hx : x ∈ c.subtreeVerts) (hy : y ∈ c.subtreeVerts) :
    ResolvesVec r (distVec G (insert v c.bag) x) (distVec G (insert v c.bag) y) ↔
    ResolvesVec (projTrace v c r) (distVec G c.bag x) (distVec G c.bag y) := by
  have hc_ne : c.bag.Nonempty := hSpec.introduce_child.1.bag_nonempty
  have hi_ne : (insert v c.bag).Nonempty := Finset.insert_nonempty v c.bag
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec.introduce_child.1.bag_isClique
  unfold projTrace
  split_ifs with h0
  · obtain ⟨u₀, hu₀⟩ := h0
    have hmin_eq : ∀ z ∈ c.subtreeVerts,
        vecMin (fun u ↦ distVec G (insert v c.bag) z u + if r u then 1 else 0) =
        vecMin (fun u ↦ distVec G c.bag z u +
          if restrictVec (Finset.subset_insert v c.bag) r u then 1 else 0) := by
      intro z hz
      obtain ⟨hdv, -⟩ := introduce_child_dist_v hG hSpec hz
      apply le_antisymm
      · refine le_vecMin hc_ne fun u ↦ ?_
        exact vecMin_le hi_ne _ ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      · refine le_vecMin hi_ne fun u ↦ ?_
        by_cases huK : u.1 ∈ c.bag
        · exact vecMin_le hc_ne _ ⟨u.1, huK⟩
        · have huv : u.1 = v := (Finset.mem_insert.mp u.2).resolve_right huK
          have hle_u₀ := vecMin_le hc_ne
            (fun w ↦ distVec G c.bag z w +
              if restrictVec (Finset.subset_insert v c.bag) r w then 1 else 0) u₀
          have hup := dist_le_distToSet_add_one hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
            (x := z) (Finset.mem_coe.mpr u₀.2)
          have hval : (distVec G c.bag z u₀ +
              if restrictVec (Finset.subset_insert v c.bag) r u₀ then 1 else 0) =
              G.dist z u₀.1 := by
            simp [restrictVec_apply, hu₀, distVec_apply]
          simp only [distVec_apply] at hle_u₀ hval ⊢
          rw [huv, hdv]
          omega
    rw [resolvesVec_iff, resolvesVec_iff]
    rw [hmin_eq x hx, hmin_eq y hy]
  · -- `∀ u : c.bag, r u = true`, and since `IsValidTrace r`, we must have `r v = false`.
    push Not at h0
    have hrv : r ⟨v, Finset.mem_insert_self v c.bag⟩ = false := by
      obtain ⟨w, hw⟩ := hr
      by_cases hwK : w.1 ∈ c.bag
      · have htrue := h0 ⟨w.1, hwK⟩
        have : w = ⟨w.1, Finset.mem_insert_of_mem hwK⟩ := rfl
        rw [this] at hw
        exact (htrue hw).elim
      · have hwv : w.1 = v := (Finset.mem_insert.mp w.2).resolve_right hwK
        have heq : (⟨v, Finset.mem_insert_self v c.bag⟩ : ↥(insert v c.bag)) = w :=
          Subtype.ext hwv.symm
        rwa [heq]
    have hmin_lhs : ∀ z ∈ c.subtreeVerts,
        vecMin (fun u ↦ distVec G (insert v c.bag) z u + if r u then 1 else 0) =
        distToSet G z (c.bag : Set V) + 1 := by
      intro z hz
      obtain ⟨hdv, -⟩ := introduce_child_dist_v hG hSpec hz
      apply le_antisymm
      · have hle := vecMin_le hi_ne
          (fun u ↦ distVec G (insert v c.bag) z u + if r u then 1 else 0)
          ⟨v, Finset.mem_insert_self v c.bag⟩
        have hval : (distVec G (insert v c.bag) z ⟨v, Finset.mem_insert_self v c.bag⟩ +
            if r ⟨v, Finset.mem_insert_self v c.bag⟩ then 1 else 0) =
            distToSet G z (c.bag : Set V) + 1 := by
          simp [distVec_apply, hrv, hdv]
        omega
      · refine le_vecMin hi_ne fun u ↦ ?_
        by_cases huK : u.1 ∈ c.bag
        · have hr_true : r u = true := by
            have hne := h0 ⟨u.1, huK⟩
            cases hval : r u <;> simp_all
          have hdist_ge := distToSet_le (G := G) (x := z) (Finset.mem_coe.mpr huK)
          simp only [distVec_apply, hr_true, ↓reduceIte]
          omega
        · have huv : u.1 = v := (Finset.mem_insert.mp u.2).resolve_right huK
          simp only [distVec_apply]
          rw [huv, hdv]
          omega
    have hmin_rhs : ∀ z : V,
        vecMin (fun u ↦ distVec G c.bag z u + if (false : Bool) then 1 else 0) =
        distToSet G z (c.bag : Set V) := by
      intro z
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact vecMin_distVec hc_ne z
    rw [resolvesVec_iff, resolvesVec_iff]
    rw [hmin_lhs x hx, hmin_lhs y hy, hmin_rhs x, hmin_rhs y]
    omega

/-- **Repaired Definition `compatible_introduce`, Type 1 (`arXiv:2303.10646`, `main.tex:543-553`)**:
decidable compatibility for an introduce node `NiceCliqueTree.introduce v c` when `v ∉ I.sI`. -/
@[expose, nolint defsWithUnderscore]
def IntroCompat1 (v : V) (c : NiceCliqueTree V)
    (I : EMDData (insert v c.bag)) (I₁ : EMDData c.bag) : Prop :=
  v ∉ I.sI ∧
  I₁.sI = I.sI ∧
  I₁.dExt ⊆ I.dExt.image (projTrace v c) ∧
  I.dInt ⊆ I₁.dInt.image (fun r ↦ extendVec r v true) ∧
  (∀ pq ∈ I.dPair,
    if (pq.1 ⟨v, Finset.mem_insert_self v c.bag⟩).1 = 0 then
      SetResolvesVec I₁.dInt (fun _ ↦ 1)
        (restrictVec (Finset.subset_insert v c.bag) (toNat5 pq.2))
    else
      if vecMin (toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2)) ≤
          vecMin (toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1)) + 1 then
        (restrictVec (Finset.subset_insert v c.bag) pq.1,
          restrictVec (Finset.subset_insert v c.bag) pq.2) ∈ I₁.dPair
      else
        I₁.dInt.Nonempty) ∧
  (∀ p ∈ insideDist2 c,
    (p, fun _ ↦ ⟨1, by omega⟩) ∈ I₁.dPair ∨
    SetResolvesVec I.dExt
      (extendVec (fun _ ↦ 1) v 0)
      (extendVec (toNat4 p) v (vecMin (toNat4 p) + 1)))

@[nolint defsWithUnderscore] instance instDecidableIntroCompat1 (v : V) (c : NiceCliqueTree V)
    (I : EMDData (insert v c.bag)) (I₁ : EMDData c.bag) :
    Decidable (IntroCompat1 v c I I₁) := by
  dsimp only [IntroCompat1]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ ?_ ?_))))
  · exact Finset.decidableDforallFinset
  · exact Finset.decidableDforallFinset

/-- **Repaired Definition `compatible_introduce`, Type 2 (`arXiv:2303.10646`, `main.tex:543-553`)**:
decidable compatibility for an introduce node `NiceCliqueTree.introduce v c` when `v ∈ I.sI`. -/
@[expose, nolint defsWithUnderscore]
def IntroCompat2 (v : V) (c : NiceCliqueTree V)
    (I : EMDData (insert v c.bag)) (I₂ : EMDData c.bag) : Prop :=
  v ∈ I.sI ∧
  I₂.sI = I.sI.erase v ∧
  I₂.dExt ⊆ insert (fun _ ↦ false) (I.dExt.image (projTrace v c)) ∧
  I.dInt.erase (extendVec (fun _ ↦ true) v false) ⊆ I₂.dInt.image (fun r ↦ extendVec r v true) ∧
  (∀ pq ∈ I.dPair,
    (pq.1 ⟨v, Finset.mem_insert_self v c.bag⟩).1 = (pq.2 ⟨v, Finset.mem_insert_self v c.bag⟩).1 →
      if vecMin (toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2)) ≤
          vecMin (toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1)) + 1 then
        (restrictVec (Finset.subset_insert v c.bag) pq.1,
          restrictVec (Finset.subset_insert v c.bag) pq.2) ∈ I₂.dPair
      else
        I₂.dInt.Nonempty)

@[nolint defsWithUnderscore] instance instDecidableIntroCompat2 (v : V) (c : NiceCliqueTree V)
    (I : EMDData (insert v c.bag)) (I₂ : EMDData c.bag) :
    Decidable (IntroCompat2 v c I I₂) := by
  dsimp only [IntroCompat2]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance ?_)))
  exact Finset.decidableDforallFinset

/-- **Lemma `join_node1` (`arXiv:2303.10646`, `main.tex:581-595`)**: if `I₁` is Type-1 compatible
with `I` at `NiceCliqueTree.introduce v c`, then every solution `S` of `I₁` is a solution of
`I`. -/
theorem isEMDSolution_introduce_of_compat1 {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag} (hI : IsValidEMDInstance G (.introduce v c) I)
    {I₁ : EMDData c.bag} (hcompat : IntroCompat1 v c I I₁)
    {S : Finset V} (hS : IsEMDSolution G c I₁ S) :
    IsEMDSolution G (.introduce v c) I S := by
  have hSpec_c := hSpec.introduce_child
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hi_ne : (insert v c.bag).Nonempty := Finset.insert_nonempty v c.bag
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  have hv_not_bag : v ∉ c.bag := fun h ↦ hv_not (c.bag_subset_subtreeVerts h)
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
  obtain ⟨hv_not_SI, hSI, hDext, hDint, hI4, hI5⟩ := hcompat
  have hS_sub : S ⊆ (NiceCliqueTree.introduce v c).subtreeVerts :=
    hS.1.trans (Finset.subset_insert v _)
  have hS4 : S ∩ (NiceCliqueTree.introduce v c).bag = I.sI := by
    change S ∩ insert v c.bag = I.sI
    have hv_not_S : v ∉ S := fun hvS ↦ hv_not (hS.1 hvS)
    have heq : S ∩ insert v c.bag = S ∩ c.bag := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨huS, h⟩ ↦ ⟨huS, h.resolve_left fun huv ↦ hv_not_S (huv ▸ huS)⟩,
        fun ⟨huS, huK⟩ ↦ ⟨huS, Or.inr huK⟩⟩
    rw [heq, hS.2.2.2.2, hSI]
  -- Helper: `(v, x)` is resolved for every `x ∈ c.subtreeVerts`.
  have hres_vx : ∀ x ∈ c.subtreeVerts,
      SetResolves G (S : Set V) v x ∨
        SetResolvesVec I.dExt
          (distVec G (insert v c.bag) v) (distVec G (insert v c.bag) x) := by
    intro x hx
    by_cases hdx2 : distToSet G x (c.bag : Set V) ≤ 2
    · let p : c.bag → Fin 4 := fun u ↦ ⟨G.dist x u.1, by
        have := dist_le_distToSet_add_one hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
          (x := x) (Finset.mem_coe.mpr u.2)
        omega⟩
      have hxp : distVec G c.bag x = toNat4 p := rfl
      have hp_in : p ∈ insideDist2 c := (mem_insideDist2_iff hG hSpec_c p).mpr ⟨x, hx, hdx2, hxp⟩
      rcases hI5 p hp_in with hpair | hext
      · have hv_dist : distVec G c.bag v = toNat5 (fun _ : c.bag ↦ ⟨1, by omega⟩) := by
          ext ⟨u, hu⟩; simp [distVec_apply, toNat5_apply, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)]
        obtain ⟨s, hs, hne⟩ := hS.2.2.2.1 _ hpair x hx hxp v hv_not hv_dist
        exact Or.inl ⟨s, hs, Ne.symm hne⟩
      · right
        have hv_eq := introduce_self_distVec hSpec
        have hx_eq : distVec G (insert v c.bag) x =
            extendVec (toNat4 p) v (vecMin (toNat4 p) + 1) := by
          obtain ⟨hdv, -⟩ := introduce_child_dist_v hG hSpec hx
          have hmin : vecMin (toNat4 p) = distToSet G x (c.bag : Set V) := by
            rw [← hxp, vecMin_distVec hc_ne]
          ext ⟨u, hu⟩
          by_cases huK : u ∈ c.bag
          · simp [distVec_apply, extendVec_apply, huK, toNat4_apply, p]
          · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
            subst huv
            simp [distVec_apply, extendVec_apply, hv_not_bag, hdv, hmin]
        rwa [hv_eq, hx_eq]
    · -- `d(x, c.bag) ≥ 3`: use `I.dExt.Nonempty ∨ I.sI.Nonempty`!
      rcases hI.2.2.2.1 with ⟨r, hr_ext⟩ | ⟨s, hs_SI⟩
      · dsimp only [NiceCliqueTree.bag_introduce] at r hr_ext
        right
        refine ⟨r, hr_ext, ?_⟩
        obtain ⟨hdv, hdset⟩ := introduce_child_dist_v hG hSpec hx
        dsimp only [NiceCliqueTree.bag_introduce]
        rw [resolvesVec_iff]
        have hv_le : vecMin
            (fun u ↦ distVec G (insert v c.bag) v u + if r u then 1 else 0) ≤ 1 := by
          have hle := vecMin_le hi_ne
            (fun u ↦ distVec G (insert v c.bag) v u + if r u then 1 else 0)
            ⟨v, Finset.mem_insert_self v c.bag⟩
          have hval : (distVec G (insert v c.bag) v ⟨v, Finset.mem_insert_self v c.bag⟩ +
              if r ⟨v, Finset.mem_insert_self v c.bag⟩ then 1 else 0) ≤ 1 := by
            simp only [distVec_apply, G.dist_self, zero_add]
            split_ifs <;> omega
          exact hle.trans hval
        have hx_ge : 3 ≤ vecMin
            (fun u ↦ distVec G (insert v c.bag) x u + if r u then 1 else 0) := by
          refine le_vecMin hi_ne fun u ↦ ?_
          have hle := distToSet_le (G := G) (x := x) (Finset.mem_coe.mpr u.2)
          simp only [distVec_apply]; omega
        exact ne_of_lt (lt_of_le_of_lt hv_le (lt_of_lt_of_le (by omega) hx_ge))
      · left
        have hs_S : s ∈ S := (Finset.mem_inter.mp (hS4.symm ▸ hs_SI)).1
        have hs_cbag : s ∈ c.bag := by
          have hs_bag := hI.1 hs_SI
          rw [NiceCliqueTree.bag_introduce, Finset.mem_insert] at hs_bag
          exact hs_bag.resolve_left (fun h ↦ hv_not_SI (h ▸ hs_SI))
        have hsv : G.dist s v = 1 := G.dist_eq_one_iff_adj.mpr (hv_adj s hs_cbag).symm
        have hsx : 3 ≤ G.dist s x := by
          have := distToSet_le (G := G) (x := x) (Finset.mem_coe.mpr hs_cbag)
          have hcm : G.dist s x = G.dist x s := G.dist_comm
          omega
        exact ⟨s, Finset.mem_coe.mpr hs_S, by rw [resolves_iff]; omega⟩
  refine ⟨hS_sub, ?_, ?_, ?_, hS4⟩
  · intro x hx y hy hne
    rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx hy
    rcases hx with rfl | hxc <;> rcases hy with rfl | hyc
    · exact (hne rfl).elim
    · exact hres_vx y hyc
    · rcases hres_vx x hxc with ⟨s, hs, hres⟩ | ⟨r, hr, hres⟩
      · exact Or.inl ⟨s, hs, Ne.symm hres⟩
      · exact Or.inr ⟨r, hr, hres.symm⟩
    · rcases hS.2.1 x hxc y hyc hne with hres | ⟨r', hr', hres⟩
      · exact Or.inl hres
      · rcases Finset.mem_image.mp (hDext hr') with ⟨r, hr_ext, rfl⟩
        exact Or.inr ⟨r, hr_ext,
          (resolvesVec_introduce_iff hG hSpec (hI.2.2.1 r hr_ext) hxc hyc).mpr hres⟩
  · intro r hr
    rcases Finset.mem_image.mp (hDint hr) with ⟨r', hr', rfl⟩
    obtain ⟨s, hs, htr⟩ := hS.2.2.1 r' hr'
    refine ⟨s, hs, ?_⟩
    change traceVec G (insert v c.bag) s = extendVec r' v true
    rw [introduce_child_traceVec hG hSpec (hS.1 hs), htr]
  · intro pq hpq x hx hxp y hy hyq
    dsimp only [NiceCliqueTree.bag_introduce] at hxp hyq
    have h4 := hI4 pq hpq
    have hy_not_c : y ∉ c.subtreeVerts := fun h ↦ hy (Finset.mem_insert_of_mem h)
    split_ifs at h4 with hv0 hclose
    · -- `pq.1 v = 0`, so `x = v`!
      have hxv : x = v := by
        have h := congrFun hxp ⟨v, Finset.mem_insert_self v c.bag⟩
        simp only [distVec_apply, toNat4_apply] at h
        rw [hv0] at h
        exact (hG.dist_eq_zero_iff).mp h
      subst hxv
      obtain ⟨r', hr'_int, hr'_res⟩ := h4
      obtain ⟨s, hs, htr⟩ := hS.2.2.1 r' hr'_int
      have hsep_sx : Separates G (c.bag : Set V) s x :=
        hSpec_c.separates_of_mem_notMem (hS.1 hs) hv_not
      have hsep_sy : Separates G (c.bag : Set V) s y :=
        hSpec_c.separates_of_mem_notMem (hS.1 hs) hy_not_c
      have hx_vec : distVec G c.bag x = fun _ ↦ 1 := by
        ext ⟨u, hu⟩; simp [distVec_apply, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)]
      have hy_vec : distVec G c.bag y =
          restrictVec (Finset.subset_insert x c.bag) (toNat5 pq.2) := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
      have hs_res := (resolves_iff_resolvesVec_of_separates hG hKcl_c hc_ne
        hsep_sx hsep_sy).mpr (by rw [htr, hx_vec, hy_vec]; exact hr'_res)
      exact ⟨s, Finset.mem_coe.mpr hs, hs_res⟩
    · have hxc : x ∈ c.subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx
        refine hx.resolve_left fun hxv ↦ hv0 ?_
        have h := congrFun hxp ⟨v, Finset.mem_insert_self v c.bag⟩
        simp only [distVec_apply, hxv, G.dist_self, toNat4_apply] at h
        exact h.symm
      have hxp' : distVec G c.bag x =
          toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1) := by
        ext ⟨u, hu⟩; exact congrFun hxp ⟨u, Finset.mem_insert_of_mem hu⟩
      have hyq' : distVec G c.bag y =
          toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2) := by
        ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
      exact hS.2.2.2.1 _ h4 x hxc hxp' y hy_not_c hyq'
    · have hxc : x ∈ c.subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx
        refine hx.resolve_left fun hxv ↦ hv0 ?_
        have h := congrFun hxp ⟨v, Finset.mem_insert_self v c.bag⟩
        simp only [distVec_apply, hxv, G.dist_self, toNat4_apply] at h
        exact h.symm
      obtain ⟨r', hr'⟩ := h4
      obtain ⟨s, hs, -⟩ := hS.2.2.1 r' hr'
      have hsep_ys : Separates G (c.bag : Set V) y s :=
        (hSpec_c.separates_of_mem_notMem (hS.1 hs) hy_not_c).symm
      have hdx_eq : distToSet G x (c.bag : Set V) =
          vecMin (toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1)) := by
        rw [← vecMin_distVec hc_ne x]
        congr 1; ext ⟨u, hu⟩; exact congrFun hxp ⟨u, Finset.mem_insert_of_mem hu⟩
      have hdy_eq : distToSet G y (c.bag : Set V) =
          vecMin (toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2)) := by
        rw [← vecMin_distVec hc_ne y]
        congr 1; ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
      have hlt := resolve_far_of_separates hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
        (x₁ := x) hsep_ys (by omega)
      exact ⟨s, Finset.mem_coe.mpr hs, ne_of_lt hlt⟩

/-- **Lemma `join_node2` (`arXiv:2303.10646`, `main.tex:596-611`)**: if `I₂` is Type-2 compatible
with `I` at `NiceCliqueTree.introduce v c`, then for every solution `S` of `I₂`, `insert v S` is a
solution of `I` of cardinality `S.card + 1`. -/
theorem isEMDSolution_introduce_of_compat2 {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag} (hI : IsValidEMDInstance G (.introduce v c) I)
    {I₂ : EMDData c.bag} (hcompat : IntroCompat2 v c I I₂)
    {S : Finset V} (hS : IsEMDSolution G c I₂ S) :
    IsEMDSolution G (.introduce v c) I (insert v S) ∧ (insert v S).card = S.card + 1 := by
  have hSpec_c := hSpec.introduce_child
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  have hv_not_S : v ∉ S := fun hvS ↦ hv_not (hS.1 hvS)
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
  obtain ⟨hv_SI, hSI, hDext, hDint, hI4⟩ := hcompat
  have hS_sub : insert v S ⊆ (NiceCliqueTree.introduce v c).subtreeVerts :=
    Finset.insert_subset_insert v hS.1
  have hS4 : insert v S ∩ (NiceCliqueTree.introduce v c).bag = I.sI := by
    change insert v S ∩ insert v c.bag = I.sI
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | huS <;> rcases h2 with huv | huK
      · exact hv_SI
      · exact hv_SI
      · subst huv; exact (hv_not_S huS).elim
      · have : u ∈ S ∩ c.bag := Finset.mem_inter.mpr ⟨huS, huK⟩
        rw [hS.2.2.2.2, hSI] at this
        exact Finset.erase_subset v _ this
    · intro hu
      by_cases huv : u = v
      · subst huv; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · have hu_er : u ∈ I₂.sI := by rw [hSI]; exact Finset.mem_erase.mpr ⟨huv, hu⟩
        rw [← hS.2.2.2.2] at hu_er
        obtain ⟨huS, huK⟩ := Finset.mem_inter.mp hu_er
        exact ⟨Or.inr huS, Or.inr huK⟩
  refine ⟨⟨hS_sub, ?_, ?_, ?_, hS4⟩, Finset.card_insert_of_notMem hv_not_S⟩
  · intro x hx y hy hne
    rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx hy
    rcases hx with rfl | hxc <;> rcases hy with rfl | hyc
    · exact (hne rfl).elim
    · refine Or.inl ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x S), ?_⟩
      rw [resolves_iff]
      rw [G.dist_self]
      intro h0; exact hne ((hG.dist_eq_zero_iff).mp h0.symm)
    · refine Or.inl ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y S), ?_⟩
      rw [resolves_iff]
      rw [G.dist_self]
      intro h0; exact hne ((hG.dist_eq_zero_iff).mp h0).symm
    · rcases hS.2.1 x hxc y hyc hne with ⟨s, hs, hres⟩ | ⟨r', hr', hres⟩
      · exact Or.inl ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hs)), hres⟩
      · rcases Finset.mem_insert.mp (hDext hr') with rfl | hr_img
        · -- Resolved by `fun _ ↦ false`, hence resolved by `v ∈ insert v S`!
          refine Or.inl ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v S), ?_⟩
          obtain ⟨hvx, -⟩ := introduce_child_dist_v hG hSpec hxc
          obtain ⟨hvy, -⟩ := introduce_child_dist_v hG hSpec hyc
          rw [resolvesVec_iff] at hres
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, vecMin_distVec hc_ne] at hres
          rw [resolves_iff]
          have c1 : G.dist v x = G.dist x v := G.dist_comm
          have c2 : G.dist v y = G.dist y v := G.dist_comm
          omega
        · rcases Finset.mem_image.mp hr_img with ⟨r, hr_ext, rfl⟩
          exact Or.inr ⟨r, hr_ext,
            (resolvesVec_introduce_iff hG hSpec (hI.2.2.1 r hr_ext) hxc hyc).mpr hres⟩
  · intro r hr
    dsimp only [NiceCliqueTree.bag_introduce] at r hr
    by_cases hr_self : r = extendVec (fun _ ↦ true) v false
    · refine ⟨v, Finset.mem_insert_self v S, ?_⟩
      change traceVec G (insert v c.bag) v = r
      rw [introduce_self_traceVec hG hSpec, hr_self]
    · have hr_er : r ∈ I.dInt.erase (extendVec (fun _ ↦ true) v false) :=
        Finset.mem_erase.mpr ⟨hr_self, hr⟩
      rcases Finset.mem_image.mp (hDint hr_er) with ⟨r', hr', rfl⟩
      obtain ⟨s, hs, htr⟩ := hS.2.2.1 r' hr'
      refine ⟨s, Finset.mem_insert_of_mem hs, ?_⟩
      change traceVec G (insert v c.bag) s = extendVec r' v true
      rw [introduce_child_traceVec hG hSpec (hS.1 hs), htr]
  · intro pq hpq x hx hxp y hy hyq
    dsimp only [NiceCliqueTree.bag_introduce] at pq hpq hxp hyq
    by_cases hveq : (pq.1 ⟨v, Finset.mem_insert_self v c.bag⟩).1 =
        (pq.2 ⟨v, Finset.mem_insert_self v c.bag⟩).1
    · have h4 := hI4 pq hpq hveq
      have hy_not_c : y ∉ c.subtreeVerts := fun h ↦ hy (Finset.mem_insert_of_mem h)
      have hyv : y ≠ v := fun h ↦ hy (by
        rw [h, NiceCliqueTree.subtreeVerts_introduce]; exact Finset.mem_insert_self v _)
      have hxc : x ∈ c.subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx
        refine hx.resolve_left fun hxv ↦ hyv ?_
        have h1 := congrFun hxp ⟨v, Finset.mem_insert_self v c.bag⟩
        have h2 := congrFun hyq ⟨v, Finset.mem_insert_self v c.bag⟩
        simp only [distVec_apply, hxv, G.dist_self, toNat4_apply, toNat5_apply] at h1 h2
        exact (hG.dist_eq_zero_iff).mp (by omega)
      split_ifs at h4 with hclose
      · have hxp' : distVec G c.bag x =
            toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1) := by
          ext ⟨u, hu⟩; exact congrFun hxp ⟨u, Finset.mem_insert_of_mem hu⟩
        have hyq' : distVec G c.bag y =
            toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2) := by
          ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
        obtain ⟨s, hs, hres⟩ := hS.2.2.2.1 _ h4 x hxc hxp' y hy_not_c hyq'
        exact ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hs)), hres⟩
      · obtain ⟨r', hr'⟩ := h4
        obtain ⟨s, hs, -⟩ := hS.2.2.1 r' hr'
        have hsep_ys : Separates G (c.bag : Set V) y s :=
          (hSpec_c.separates_of_mem_notMem (hS.1 hs) hy_not_c).symm
        have hdx_eq : distToSet G x (c.bag : Set V) =
            vecMin (toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1)) := by
          rw [← vecMin_distVec hc_ne x]
          congr 1; ext ⟨u, hu⟩; exact congrFun hxp ⟨u, Finset.mem_insert_of_mem hu⟩
        have hdy_eq : distToSet G y (c.bag : Set V) =
            vecMin (toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2)) := by
          rw [← vecMin_distVec hc_ne y]
          congr 1; ext ⟨u, hu⟩; exact congrFun hyq ⟨u, Finset.mem_insert_of_mem hu⟩
        have hlt := resolve_far_of_separates hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
          (x₁ := x) hsep_ys (by omega)
        exact ⟨s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs), ne_of_lt hlt⟩
    · -- `v` itself already resolves `(x, y)`!
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v S), ?_⟩
      have h1 := congrFun hxp ⟨v, Finset.mem_insert_self v c.bag⟩
      have h2 := congrFun hyq ⟨v, Finset.mem_insert_self v c.bag⟩
      simp only [distVec_apply, toNat4_apply, toNat5_apply] at h1 h2
      rw [resolves_iff]
      have c1 : G.dist v x = G.dist x v := G.dist_comm
      have c2 : G.dist v y = G.dist y v := G.dist_comm
      omega

/-- **Lemma `join_node3` (`arXiv:2303.10646`, `main.tex:613-620`)**: upper bound for introduce
nodes. -/
theorem emdDim_introduce_le {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag}
    (hI : IsValidEMDInstance G (.introduce v c) I) :
    emdDim G (.introduce v c) I ≤
      min
        (⨅ (I₁ : EMDData c.bag) (_ : IsValidEMDInstance G c I₁ ∧ IntroCompat1 v c I I₁),
          emdDim G c I₁)
        (⨅ (I₂ : EMDData c.bag) (_ : IsValidEMDInstance G c I₂ ∧ IntroCompat2 v c I I₂),
          (emdDim G c I₂ + 1)) := by
  refine le_min (le_iInf₂ fun I₁ ⟨_, hc₁⟩ ↦ ?_) (le_iInf₂ fun I₂ ⟨_, hc₂⟩ ↦ ?_)
  · by_cases htop : emdDim G c I₁ = ⊤
    · simp [htop]
    · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
      rw [← hcard]
      exact emdDim_le_of_isEMDSolution (isEMDSolution_introduce_of_compat1 hG hSpec hI hc₁ hS)
  · by_cases htop : emdDim G c I₂ = ⊤
    · simp [htop]
    · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
      obtain ⟨hsol, hsz⟩ := isEMDSolution_introduce_of_compat2 hG hSpec hI hc₂ hS
      rw [← hcard]
      calc emdDim G (.introduce v c) I ≤ ((insert v S).card : ℕ∞) := emdDim_le_of_isEMDSolution hsol
        _ = (S.card : ℕ∞) + 1 := by rw [hsz, Nat.cast_add, Nat.cast_one]

/-- **Lemma `join_node4` (`arXiv:2303.10646`, `main.tex:621-647`)**: if `S` solves `I` at
`NiceCliqueTree.introduce v c` with `v ∉ S`, then there exists a valid Type-1 compatible instance
`I₁` at `c` solved by `S`. -/
theorem exists_introCompat1_of_isEMDSolution {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag} (hI : IsValidEMDInstance G (.introduce v c) I)
    {S : Finset V} (hS : IsEMDSolution G (.introduce v c) I S) (hv : v ∉ S) :
    ∃ I₁ : EMDData c.bag, IsValidEMDInstance G c I₁ ∧ IntroCompat1 v c I I₁ ∧
      IsEMDSolution G c I₁ S := by
  classical
  have hSpec_c := hSpec.introduce_child
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  have hv_not_bag : v ∉ c.bag := fun h ↦ hv_not (c.bag_subset_subtreeVerts h)
  have hv_adj : ∀ u ∈ c.bag, G.Adj v u := hSpec.1.2.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
  have hS_sub : S ⊆ c.subtreeVerts := by
    intro s hs
    have hm := hS.1 hs
    rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hm
    exact hm.resolve_left (fun h ↦ hv (h ▸ hs))
  have hv_not_SI : v ∉ I.sI := fun h ↦ hv (Finset.mem_inter.mp (hS.2.2.2.2.symm ▸ h)).1
  have hSI_sub : I.sI ⊆ c.bag := by
    intro u hu
    have hm := hI.1 hu
    rw [NiceCliqueTree.bag_introduce, Finset.mem_insert] at hm
    exact hm.resolve_left (fun h ↦ hv_not_SI (h ▸ hu))
  let I₁ : EMDData c.bag :=
    ⟨I.sI, traceSet G c.bag S, I.dExt.image (projTrace v c), childResolvedPairs G c S⟩
  have hval : IsValidEMDInstance G c I₁ := by
    refine ⟨hSI_sub, ?_, ?_, ?_, ?_⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, -, rfl⟩
      exact isValidTrace_traceVec hc_ne s
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨r', -, rfl⟩
      exact isValidTrace_projTrace v hc_ne r'
    · rcases hI.2.2.2.1 with ⟨r, hr⟩ | hSI
      · exact Or.inl ⟨projTrace v c r, Finset.mem_image_of_mem _ hr⟩
      · exact Or.inr hSI
    · intro pq hpq; have hf := mem_childResolvedPairs_iff.mp hpq; exact ⟨hf.1, hf.2.1⟩
  have hsol : IsEMDSolution G c I₁ S := by
    refine ⟨hS_sub, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hne
      rcases hS.2.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne with
          hres | ⟨r, hr, hres⟩
      · exact Or.inl hres
      · exact Or.inr ⟨projTrace v c r, Finset.mem_image_of_mem _ hr,
          (resolvesVec_introduce_iff hG hSpec (hI.2.2.1 r hr) hx hy).mp hres⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    · intro pq hpq; exact (mem_childResolvedPairs_iff.mp hpq).2.2
    · ext u
      rw [← hS.2.2.2.2, NiceCliqueTree.bag_introduce]
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left (fun h ↦ hv (h ▸ h1))⟩⟩
  have hcompat : IntroCompat1 v c I I₁ := by
    refine ⟨hv_not_SI, rfl, Finset.Subset.rfl, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := hS.2.2.1 r hr
      exact Finset.mem_image.mpr ⟨traceVec G c.bag s, Finset.mem_image_of_mem _ hs,
        (introduce_child_traceVec hG hSpec (hS_sub hs)).symm⟩
    · intro pq hpq
      obtain ⟨⟨x₀, hx₀, hdx₀, hx₀p⟩, ⟨y₀, hy₀, hdy₀, hy₀q⟩⟩ := hI.2.2.2.2 pq hpq
      dsimp only [NiceCliqueTree.bag_introduce] at hdx₀ hx₀p hdy₀ hy₀q
      have hy₀_not_c : y₀ ∉ c.subtreeVerts := fun h ↦ hy₀ (Finset.mem_insert_of_mem h)
      split_ifs with hv0 hclose
      · have hx₀v : x₀ = v := by
          have h := congrFun hx₀p ⟨v, Finset.mem_insert_self v c.bag⟩
          simp only [distVec_apply, toNat4_apply] at h; rw [hv0] at h
          exact (hG.dist_eq_zero_iff).mp h
        subst hx₀v
        obtain ⟨s, hs, hs_res⟩ := hS.2.2.2.1 pq hpq x₀ hx₀ hx₀p y₀ hy₀ hy₀q
        have hs' : s ∈ S := Finset.mem_coe.mp hs
        have hsep_sx : Separates G (c.bag : Set V) s x₀ :=
          hSpec_c.separates_of_mem_notMem (hS_sub hs') hv_not
        have hsep_sy : Separates G (c.bag : Set V) s y₀ :=
          hSpec_c.separates_of_mem_notMem (hS_sub hs') hy₀_not_c
        have hx₀_vec : distVec G c.bag x₀ = fun _ ↦ 1 := by
          ext ⟨u, hu⟩; simp [distVec_apply, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)]
        have hy₀_vec : distVec G c.bag y₀ =
            restrictVec (Finset.subset_insert x₀ c.bag) (toNat5 pq.2) := by
          ext ⟨u, hu⟩; exact congrFun hy₀q ⟨u, Finset.mem_insert_of_mem hu⟩
        refine ⟨traceVec G c.bag s, Finset.mem_image_of_mem _ hs', ?_⟩
        rw [← hx₀_vec, ← hy₀_vec]
        exact (resolves_iff_resolvesVec_of_separates hG hKcl_c hc_ne hsep_sx hsep_sy).mp
          hs_res
      · have hx₀c : x₀ ∈ c.subtreeVerts := by
          rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx₀
          refine hx₀.resolve_left fun hxv ↦ hv0 ?_
          have h := congrFun hx₀p ⟨v, Finset.mem_insert_self v c.bag⟩
          simp only [distVec_apply, hxv, G.dist_self, toNat4_apply] at h; exact h.symm
        obtain ⟨-, hdset₀⟩ := introduce_child_dist_v hG hSpec hx₀c
        have hx₀p' : distVec G c.bag x₀ =
            toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1) := by
          ext ⟨u, hu⟩; exact congrFun hx₀p ⟨u, Finset.mem_insert_of_mem hu⟩
        have hy₀q' : distVec G c.bag y₀ =
            toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2) := by
          ext ⟨u, hu⟩; exact congrFun hy₀q ⟨u, Finset.mem_insert_of_mem hu⟩
        refine mem_childResolvedPairs_iff.mpr ⟨⟨x₀, hx₀c, hdset₀ ▸ hdx₀, hx₀p'⟩,
          ⟨y₀, hy₀_not_c, by rwa [← vecMin_distVec hc_ne y₀, hy₀q'], hy₀q'⟩, ?_⟩
        intro x hx hxp y hy hyq
        have hxp_full : distVec G (insert v c.bag) x = toNat4 pq.1 := by
          obtain ⟨hdvx, -⟩ := introduce_child_dist_v hG hSpec hx
          obtain ⟨hdvx₀, -⟩ := introduce_child_dist_v hG hSpec hx₀c
          have hmin_eq : distToSet G x (c.bag : Set V) = distToSet G x₀ (c.bag : Set V) := by
            rw [← vecMin_distVec hc_ne x, ← vecMin_distVec hc_ne x₀, hxp, hx₀p']
          ext ⟨u, hu⟩
          by_cases huK : u ∈ c.bag
          · exact congrFun hxp ⟨u, huK⟩
          · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
            subst huv
            have h0 := congrFun hx₀p ⟨u, hu⟩
            simp only [distVec_apply, toNat4_apply] at h0 ⊢
            omega
        obtain ⟨s, hs, hs_res⟩ :=
          hS.2.2.2.1 pq hpq x (Finset.mem_insert_of_mem hx) hxp_full y₀ hy₀ hy₀q
        have hs' : s ∈ S := Finset.mem_coe.mp hs
        have hsep₁ : Separates G (c.bag : Set V) s y :=
          hSpec_c.separates_of_mem_notMem (hS_sub hs') hy
        have hsep₂ : Separates G (c.bag : Set V) s y₀ :=
          hSpec_c.separates_of_mem_notMem (hS_sub hs') hy₀_not_c
        have hd_eq := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂ (hyq.trans hy₀q'.symm)
        exact ⟨s, hs, by rw [resolves_iff] at hs_res ⊢; omega⟩
      · obtain ⟨s, hs, -⟩ := hS.2.2.2.1 pq hpq x₀ hx₀ hx₀p y₀ hy₀ hy₀q
        exact ⟨traceVec G c.bag s, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hs)⟩
    · -- (I5)
      intro p hp
      by_cases hext : SetResolvesVec I.dExt
          (extendVec (fun _ ↦ 1) v 0)
          (extendVec (toNat4 p) v (vecMin (toNat4 p) + 1))
      · exact Or.inr hext
      · left
        obtain ⟨x₀, hx₀c, hdx₀, hx₀p⟩ := (mem_insideDist2_iff hG hSpec_c p).mp hp
        have hv_dist_c : distVec G c.bag v = toNat5 (fun _ : c.bag ↦ ⟨1, by omega⟩) := by
          ext ⟨u, hu⟩; simp [distVec_apply, toNat5_apply, G.dist_eq_one_iff_adj.mpr (hv_adj u hu)]
        have hv_dset : distToSet G v (c.bag : Set V) = 1 := by
          rw [← vecMin_distVec hc_ne v, hv_dist_c]
          have ⟨u, hu⟩ := hc_ne
          apply le_antisymm (vecMin_le hc_ne _ ⟨u, hu⟩)
          exact le_vecMin hc_ne fun _ ↦ le_rfl
        refine mem_childResolvedPairs_iff.mpr ⟨⟨x₀, hx₀c, hdx₀, hx₀p⟩,
          ⟨v, hv_not, by omega, hv_dist_c⟩, ?_⟩
        intro x hx hxp y hy hyq
        have hxv_ne : x ≠ v := fun h ↦ hv_not (h ▸ hx)
        rcases hS.2.1 x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self v _) hxv_ne with
            ⟨s, hs, hs_res⟩ | ⟨r, hr, hr_res⟩
        · have hs' : s ∈ S := Finset.mem_coe.mp hs
          have hsep₁ : Separates G (c.bag : Set V) s y :=
            hSpec_c.separates_of_mem_notMem (hS_sub hs') hy
          have hsep₂ : Separates G (c.bag : Set V) s v :=
            hSpec_c.separates_of_mem_notMem (hS_sub hs') hv_not
          have hd_eq := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂
            (hyq.trans hv_dist_c.symm)
          exact ⟨s, hs, by rw [resolves_iff] at hs_res ⊢; omega⟩
        · exfalso
          have hx_full : distVec G (insert v c.bag) x =
              extendVec (toNat4 p) v (vecMin (toNat4 p) + 1) := by
            obtain ⟨hdv, -⟩ := introduce_child_dist_v hG hSpec hx
            have hmin : vecMin (toNat4 p) = distToSet G x (c.bag : Set V) := by
              rw [← hxp, vecMin_distVec hc_ne]
            ext ⟨u, hu⟩
            by_cases huK : u ∈ c.bag
            · simp only [extendVec_apply, huK, ↓reduceDIte]; exact congrFun hxp ⟨u, huK⟩
            · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
              subst huv; simp [distVec_apply, extendVec_apply, hv_not_bag, hdv, hmin]
          dsimp only [NiceCliqueTree.bag_introduce] at hr_res
          rw [introduce_self_distVec hSpec, hx_full] at hr_res
          exact hext ⟨r, hr, hr_res.symm⟩
  exact ⟨I₁, hval, hcompat, hsol⟩

/-- **Lemma `join_node5` (`arXiv:2303.10646`, `main.tex:648-671`)**: if `S` solves `I` at
`NiceCliqueTree.introduce v c` with `v ∈ S`, then there exists a valid Type-2 compatible instance
`I₂` at `c` solved by `S.erase v`. -/
theorem exists_introCompat2_of_isEMDSolution {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag} (hI : IsValidEMDInstance G (.introduce v c) I)
    {S : Finset V} (hS : IsEMDSolution G (.introduce v c) I S) (hv : v ∈ S) :
    ∃ I₂ : EMDData c.bag, IsValidEMDInstance G c I₂ ∧ IntroCompat2 v c I I₂ ∧
      IsEMDSolution G c I₂ (S.erase v) := by
  classical
  have hSpec_c := hSpec.introduce_child
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hv_not : v ∉ c.subtreeVerts := hSpec.1.1
  let S₂ := S.erase v
  have hS₂_sub : S₂ ⊆ c.subtreeVerts := by
    intro s hs
    obtain ⟨hne, hsS⟩ := Finset.mem_erase.mp hs
    have hm := hS.1 hsS
    rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hm
    exact hm.resolve_left hne
  have hv_SI : v ∈ I.sI := by
    rw [← hS.2.2.2.2, NiceCliqueTree.bag_introduce]
    exact Finset.mem_inter.mpr ⟨hv, Finset.mem_insert_self v _⟩
  have hSI_sub : I.sI.erase v ⊆ c.bag := by
    intro u hu
    obtain ⟨hne, huSI⟩ := Finset.mem_erase.mp hu
    have hm := hI.1 huSI
    rw [NiceCliqueTree.bag_introduce, Finset.mem_insert] at hm
    exact hm.resolve_left hne
  let I₂ : EMDData c.bag :=
    ⟨I.sI.erase v, traceSet G c.bag S₂, insert (fun _ ↦ false) (I.dExt.image (projTrace v c)),
      childResolvedPairs G c S₂⟩
  have hval : IsValidEMDInstance G c I₂ := by
    refine ⟨hSI_sub, ?_, ?_, Or.inl ⟨fun _ ↦ false, Finset.mem_insert_self _ _⟩, ?_⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, -, rfl⟩
      exact isValidTrace_traceVec hc_ne s
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · obtain ⟨u, hu⟩ := hc_ne; exact ⟨⟨u, hu⟩, rfl⟩
      · rcases Finset.mem_image.mp hr_img with ⟨r', -, rfl⟩
        exact isValidTrace_projTrace v hc_ne r'
    · intro pq hpq; have hf := mem_childResolvedPairs_iff.mp hpq; exact ⟨hf.1, hf.2.1⟩
  have hsol : IsEMDSolution G c I₂ S₂ := by
    refine ⟨hS₂_sub, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hne
      rcases hS.2.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne with
          ⟨s, hs, hs_res⟩ | ⟨r, hr, hr_res⟩
      · by_cases hsv : s = v
        · subst hsv
          right
          refine ⟨fun _ ↦ false, Finset.mem_insert_self _ _, ?_⟩
          obtain ⟨hvx, -⟩ := introduce_child_dist_v hG hSpec hx
          obtain ⟨hvy, -⟩ := introduce_child_dist_v hG hSpec hy
          rw [resolves_iff] at hs_res
          have c1 : G.dist s x = G.dist x s := G.dist_comm
          have c2 : G.dist s y = G.dist y s := G.dist_comm
          rw [resolvesVec_iff]
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, vecMin_distVec hc_ne]
          omega
        · exact Or.inl ⟨s, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hsv, Finset.mem_coe.mp hs⟩),
            hs_res⟩
      · exact Or.inr ⟨projTrace v c r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr),
          (resolvesVec_introduce_iff hG hSpec (hI.2.2.1 r hr) hx hy).mp hr_res⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    · intro pq hpq; exact (mem_childResolvedPairs_iff.mp hpq).2.2
    · ext u
      change u ∈ S₂ ∩ c.bag ↔ u ∈ I.sI.erase v
      rw [← hS.2.2.2.2, NiceCliqueTree.bag_introduce]
      simp only [S₂, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, Or.inr h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3.resolve_left h1⟩⟩
  have hcompat : IntroCompat2 v c I I₂ := by
    refine ⟨hv_SI, rfl, Finset.Subset.rfl, ?_, ?_⟩
    · intro r hr
      obtain ⟨hr_ne, hr_int⟩ := Finset.mem_erase.mp hr
      obtain ⟨s, hs, rfl⟩ := hS.2.2.1 r hr_int
      have hsv : s ≠ v := by
        intro h; subst h; exact hr_ne (introduce_self_traceVec hG hSpec)
      have hs₂ : s ∈ S₂ := Finset.mem_erase.mpr ⟨hsv, hs⟩
      exact Finset.mem_image.mpr ⟨traceVec G c.bag s, Finset.mem_image_of_mem _ hs₂,
        (introduce_child_traceVec hG hSpec (hS₂_sub hs₂)).symm⟩
    · intro pq hpq hveq
      obtain ⟨⟨x₀, hx₀, hdx₀, hx₀p⟩, ⟨y₀, hy₀, hdy₀, hy₀q⟩⟩ := hI.2.2.2.2 pq hpq
      dsimp only [NiceCliqueTree.bag_introduce] at hdx₀ hx₀p hdy₀ hy₀q
      have hy₀_not_c : y₀ ∉ c.subtreeVerts := fun h ↦ hy₀ (Finset.mem_insert_of_mem h)
      have hy₀v : y₀ ≠ v := fun h ↦ hy₀ (by
        rw [h, NiceCliqueTree.subtreeVerts_introduce]; exact Finset.mem_insert_self v _)
      have hx₀c : x₀ ∈ c.subtreeVerts := by
        rw [NiceCliqueTree.subtreeVerts_introduce, Finset.mem_insert] at hx₀
        refine hx₀.resolve_left fun hxv ↦ hy₀v ?_
        have h1 := congrFun hx₀p ⟨v, Finset.mem_insert_self v c.bag⟩
        have h2 := congrFun hy₀q ⟨v, Finset.mem_insert_self v c.bag⟩
        simp only [distVec_apply, hxv, G.dist_self, toNat4_apply, toNat5_apply] at h1 h2
        exact (hG.dist_eq_zero_iff).mp (by omega)
      have hx₀p' : distVec G c.bag x₀ =
          toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1) := by
        ext ⟨u, hu⟩; exact congrFun hx₀p ⟨u, Finset.mem_insert_of_mem hu⟩
      have hy₀q' : distVec G c.bag y₀ =
          toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2) := by
        ext ⟨u, hu⟩; exact congrFun hy₀q ⟨u, Finset.mem_insert_of_mem hu⟩
      split_ifs with hclose
      · obtain ⟨-, hdset₀⟩ := introduce_child_dist_v hG hSpec hx₀c
        refine mem_childResolvedPairs_iff.mpr ⟨⟨x₀, hx₀c, hdset₀ ▸ hdx₀, hx₀p'⟩,
          ⟨y₀, hy₀_not_c, by rwa [← vecMin_distVec hc_ne y₀, hy₀q'], hy₀q'⟩, ?_⟩
        intro x hx hxp y hy hyq
        have hxp_full : distVec G (insert v c.bag) x = toNat4 pq.1 := by
          obtain ⟨hdvx, -⟩ := introduce_child_dist_v hG hSpec hx
          obtain ⟨hdvx₀, -⟩ := introduce_child_dist_v hG hSpec hx₀c
          have hmin_eq : distToSet G x (c.bag : Set V) = distToSet G x₀ (c.bag : Set V) := by
            rw [← vecMin_distVec hc_ne x, ← vecMin_distVec hc_ne x₀, hxp, hx₀p']
          ext ⟨u, hu⟩
          by_cases huK : u ∈ c.bag
          · exact congrFun hxp ⟨u, huK⟩
          · have huv : u = v := (Finset.mem_insert.mp hu).resolve_right huK
            subst huv
            have h0 := congrFun hx₀p ⟨u, hu⟩
            simp only [distVec_apply, toNat4_apply] at h0 ⊢
            omega
        obtain ⟨s, hs, hs_res⟩ :=
          hS.2.2.2.1 pq hpq x (Finset.mem_insert_of_mem hx) hxp_full y₀ hy₀ hy₀q
        have hsv : s ≠ v := by
          intro hsv; subst hsv
          have h1 := congrFun hxp_full ⟨s, Finset.mem_insert_self s c.bag⟩
          have h2 := congrFun hy₀q ⟨s, Finset.mem_insert_self s c.bag⟩
          simp only [distVec_apply, toNat4_apply, toNat5_apply] at h1 h2
          rw [resolves_iff] at hs_res
          have c1 : G.dist s x = G.dist x s := G.dist_comm
          have c2 : G.dist s y₀ = G.dist y₀ s := G.dist_comm
          omega
        have hs₂ : s ∈ S₂ := Finset.mem_erase.mpr ⟨hsv, Finset.mem_coe.mp hs⟩
        have hsep₁ : Separates G (c.bag : Set V) s y :=
          hSpec_c.separates_of_mem_notMem (hS₂_sub hs₂) hy
        have hsep₂ : Separates G (c.bag : Set V) s y₀ :=
          hSpec_c.separates_of_mem_notMem (hS₂_sub hs₂) hy₀_not_c
        have hd_eq := dist_eq_of_separates_of_distVec_eq hG hsep₁ hsep₂ (hyq.trans hy₀q'.symm)
        exact ⟨s, Finset.mem_coe.mpr hs₂, by rw [resolves_iff] at hs_res ⊢; omega⟩
      · obtain ⟨s, hs, hs_res⟩ := hS.2.2.2.1 pq hpq x₀ hx₀ hx₀p y₀ hy₀ hy₀q
        have hsv : s ≠ v := by
          intro hsv; subst hsv
          have h1 := congrFun hx₀p ⟨s, Finset.mem_insert_self s c.bag⟩
          have h2 := congrFun hy₀q ⟨s, Finset.mem_insert_self s c.bag⟩
          simp only [distVec_apply, toNat4_apply, toNat5_apply] at h1 h2
          rw [resolves_iff] at hs_res
          have c1 : G.dist s x₀ = G.dist x₀ s := G.dist_comm
          have c2 : G.dist s y₀ = G.dist y₀ s := G.dist_comm
          omega
        exact ⟨traceVec G c.bag s, Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hsv, Finset.mem_coe.mp hs⟩)⟩
  exact ⟨I₂, hval, hcompat, hsol⟩

/-- **Lemma `node_introduce_main` (`arXiv:2303.10646`, `main.tex:556-562`)**: exact introduce-node
recurrence for the extended metric dimension. -/
theorem emdDim_introduce_eq {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I : EMDData (NiceCliqueTree.introduce v c).bag}
    (hI : IsValidEMDInstance G (.introduce v c) I) :
    emdDim G (.introduce v c) I =
      min
        (⨅ (I₁ : EMDData c.bag) (_ : IsValidEMDInstance G c I₁ ∧ IntroCompat1 v c I I₁),
          emdDim G c I₁)
        (⨅ (I₂ : EMDData c.bag) (_ : IsValidEMDInstance G c I₂ ∧ IntroCompat2 v c I I₂),
          (emdDim G c I₂ + 1)) := by
  apply le_antisymm (emdDim_introduce_le hG hSpec hI)
  by_cases htop : emdDim G (.introduce v c) I = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
    rw [← hcard]
    by_cases hv : v ∈ S
    · obtain ⟨I₂, hval₂, hc₂, hsol₂⟩ := exists_introCompat2_of_isEMDSolution hG hSpec hI hS hv
      refine (min_le_right _ _).trans ((iInf_le _ I₂).trans ((iInf_le _ ⟨hval₂, hc₂⟩).trans ?_))
      have hle := emdDim_le_of_isEMDSolution hsol₂
      have hsz : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
      calc emdDim G c I₂ + 1 ≤ ((S.erase v).card : ℕ∞) + 1 := add_le_add hle le_rfl
        _ = (S.card : ℕ∞) := by rw [← hsz, Nat.cast_add, Nat.cast_one]
    · obtain ⟨I₁, hval₁, hc₁, hsol₁⟩ := exists_introCompat1_of_isEMDSolution hG hSpec hI hS hv
      exact (min_le_left _ _).trans ((iInf_le _ I₁).trans ((iInf_le _ ⟨hval₁, hc₁⟩).trans
        (emdDim_le_of_isEMDSolution hsol₁)))

end IntroduceDP

/-! ### Forget node (`arXiv:2303.10646`, Section 3.2.4, `main.tex:675-765`) -/

section ForgetDP

variable {V : Type*} [DecidableEq V]

/-- Extension of an outer `Fin 5` distance vector across a forget node (`f⁺(q)` in `main.tex:683`):
assigns `min(q) + 1` at the forgotten vertex `v`. -/
@[expose, nolint defsWithUnderscore]
def forgetExtendOuter (v : V) (c : NiceCliqueTree V)
    (q : ↥(c.bag.erase v) → Fin 5) : c.bag → Fin 5 :=
  extendErase v q (toFin5 (vecMin (toNat5 q) + 1))

private lemma forget_outer_dist_v {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {y : V} (hy : y ∉ c.subtreeVerts) :
    G.dist y v = distToSet G y ((c.bag.erase v : Finset V) : Set V) + 1 ∧
      distToSet G y (c.bag : Set V) = distToSet G y ((c.bag.erase v : Finset V) : Set V) := by
  have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
  have hc_ne : c.bag.Nonempty := hSpec.forget_child.1.bag_nonempty
  have hv_bag : v ∈ c.bag := hSpec.1.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec.forget_child.1.bag_isClique
  have hv_adj : ∀ u ∈ c.bag.erase v, G.Adj v u := fun u hu ↦
    hKcl_c (Finset.mem_coe.mpr hv_bag) (Finset.mem_coe.mpr (Finset.erase_subset v _ hu))
      (Finset.mem_erase.mp hu).1.symm
  have hdv : G.dist y v = distToSet G y ((c.bag.erase v : Finset V) : Set V) + 1 := by
    have hv_sub : v ∈ (NiceCliqueTree.forget v c).subtreeVerts := c.bag_subset_subtreeVerts hv_bag
    have hsep : Separates G ((c.bag.erase v : Finset V) : Set V) v y :=
      hSpec.separates_of_mem_notMem hv_sub hy
    obtain ⟨u, huK, hsum⟩ := exists_mem_dist_add_dist_eq hG hsep
    have hvu : G.dist v u = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj u (Finset.mem_coe.mp huK))
    have hlo : distToSet G y ((c.bag.erase v : Finset V) : Set V) + 1 ≤ G.dist y v := by
      have := distToSet_le (G := G) (x := y) huK
      have c1 : G.dist v y = G.dist y v := G.dist_comm
      have c2 : G.dist u y = G.dist y u := G.dist_comm
      omega
    obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y)
      (Finset.coe_nonempty.mpr hf_ne)
    have hwv : G.dist w v = 1 :=
      G.dist_eq_one_iff_adj.mpr (hv_adj w (Finset.mem_coe.mp hwK)).symm
    have htri : G.dist y v ≤ G.dist y w + G.dist w v := hG.dist_triangle
    omega
  refine ⟨hdv, le_antisymm ?_ ?_⟩
  · obtain ⟨w, hwK, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := y)
      (Finset.coe_nonempty.mpr hf_ne)
    rw [← hweq]
    exact distToSet_le (G := G) (x := y)
      (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hwK)))
  · refine le_distToSet (Finset.coe_nonempty.mpr hc_ne) ?_
    intro u hu
    by_cases huv : u = v
    · subst huv; rw [hdv]; omega
    · exact distToSet_le (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv, Finset.mem_coe.mp hu⟩))

/-- **Repaired Lemma `resolved_outside2` (`arXiv:2303.10646`, `main.tex:712-721`, valid traces)**:
for any valid trace `r` on `c.bag.erase v` (at least one `false` coordinate) and any vertices
`x, y`, `extendErase v r true` resolves `(distVec G c.bag x, distVec G c.bag y)` iff `r` resolves
`(distVec G (c.bag.erase v) x, distVec G (c.bag.erase v) y)`. -/
theorem resolvesVec_forget_iff {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {r : ↥(c.bag.erase v) → Bool} (hr : IsValidTrace r) (x y : V) :
    ResolvesVec (extendErase v r true) (distVec G c.bag x) (distVec G c.bag y) ↔
    ResolvesVec r (distVec G (c.bag.erase v) x) (distVec G (c.bag.erase v) y) := by
  have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
  have hc_ne : c.bag.Nonempty := hSpec.forget_child.1.bag_nonempty
  have hv_bag : v ∈ c.bag := hSpec.1.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec.forget_child.1.bag_isClique
  obtain ⟨u₀, hu₀⟩ := hr
  have hmin_eq : ∀ z : V,
      vecMin (fun u ↦ distVec G c.bag z u + if extendErase v r true u then 1 else 0) =
      vecMin (fun u ↦ distVec G (c.bag.erase v) z u + if r u then 1 else 0) := by
    intro z
    apply le_antisymm
    · refine le_vecMin hf_ne fun u ↦ ?_
      have hu_ne : u.1 ≠ v := (Finset.mem_erase.mp u.2).1
      have hle := vecMin_le hc_ne
        (fun w ↦ distVec G c.bag z w + if extendErase v r true w then 1 else 0)
        ⟨u.1, Finset.erase_subset v c.bag u.2⟩
      simpa [distVec_apply, extendErase_apply, hu_ne] using hle
    · refine le_vecMin hc_ne fun u ↦ ?_
      by_cases huv : u.1 = v
      · have hle_u₀ := vecMin_le hf_ne
          (fun w ↦ distVec G (c.bag.erase v) z w + if r w then 1 else 0) u₀
        have hu₀_ne : u₀.1 ≠ v := (Finset.mem_erase.mp u₀.2).1
        have hadj : G.Adj v u₀.1 := hKcl_c (Finset.mem_coe.mpr hv_bag)
          (Finset.mem_coe.mpr (Finset.erase_subset v _ u₀.2)) hu₀_ne.symm
        have htri : G.dist z u₀.1 ≤ G.dist z v + G.dist v u₀.1 := hG.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr hadj] at htri
        have hval : (distVec G (c.bag.erase v) z u₀ + if r u₀ then 1 else 0) = G.dist z u₀.1 := by
          simp [hu₀, distVec_apply]
        simp only [distVec_apply] at hle_u₀ hval ⊢
        simp only [extendErase_apply, huv, ↓reduceDIte, ↓reduceIte]
        omega
      · have hle := vecMin_le hf_ne
          (fun w ↦ distVec G (c.bag.erase v) z w + if r w then 1 else 0)
          ⟨u.1, Finset.mem_erase.mpr ⟨huv, u.2⟩⟩
        simpa [distVec_apply, extendErase_apply, huv] using hle
  rw [resolvesVec_iff, resolvesVec_iff]
  rw [hmin_eq x, hmin_eq y]

/-- **Repaired Definition `compatible_forget` (`arXiv:2303.10646`, `main.tex:689-699`)**:
decidable compatibility of child instance `I₁` at `c` with parent instance `I` at
`NiceCliqueTree.forget v c`. -/
@[expose, nolint defsWithUnderscore]
def ForgetCompat (v : V) (c : NiceCliqueTree V)
    (I : EMDData (c.bag.erase v)) (I₁ : EMDData c.bag) : Prop :=
  (I₁.sI = I.sI ∨ I₁.sI = insert v I.sI) ∧
  I₁.dExt ⊆ I.dExt.image (fun r ↦ extendErase v r true) ∧
  (∀ r ∈ I.dInt,
    extendErase v r false ∈ I₁.dInt ∨
    extendErase v r true ∈ I₁.dInt ∨
    (r = (fun _ ↦ false) ∧ extendErase v (fun _ ↦ true) false ∈ I₁.dInt)) ∧
  (∀ pq ∈ I.dPair, ∀ p' ∈ insideDist2 c,
    restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
      if vecMin (toNat5 (forgetExtendOuter v c pq.2)) ≤ vecMin (toNat4 p') + 1 then
        (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair
      else
        I₁.dInt.Nonempty)

@[nolint defsWithUnderscore] instance instDecidableForgetCompat (v : V) (c : NiceCliqueTree V)
    (I : EMDData (c.bag.erase v)) (I₁ : EMDData c.bag) :
    Decidable (ForgetCompat v c I I₁) := by
  dsimp only [ForgetCompat]
  have _ : ∀ pq ∈ I.dPair,
      Decidable (∀ p' ∈ insideDist2 c,
        restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
          if vecMin (toNat5 (forgetExtendOuter v c pq.2)) ≤ vecMin (toNat4 p') + 1 then
            (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair
          else
            I₁.dInt.Nonempty) :=
    fun _ _ ↦ Finset.decidableDforallFinset
  have _ : Decidable (∀ pq ∈ I.dPair, ∀ p' ∈ insideDist2 c,
        restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
          if vecMin (toNat5 (forgetExtendOuter v c pq.2)) ≤ vecMin (toNat4 p') + 1 then
            (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair
          else
            I₁.dInt.Nonempty) :=
    Finset.decidableDforallFinset
  infer_instance

/-- **Lemma `calcul_forget1` (`arXiv:2303.10646`, `main.tex:723-738`)**: if `I₁` is
forget-compatible with `I` at `NiceCliqueTree.forget v c`, then every solution `S` of `I₁` is a
solution of `I`. -/
theorem isEMDSolution_forget_of_compat {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {I : EMDData (NiceCliqueTree.forget v c).bag} (hI : IsValidEMDInstance G (.forget v c) I)
    {I₁ : EMDData c.bag} (hcompat : ForgetCompat v c I I₁)
    {S : Finset V} (hS : IsEMDSolution G c I₁ S) :
    IsEMDSolution G (.forget v c) I S := by
  have hSpec_c := hSpec.forget_child
  have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hcompat
  have hv_not_SI : v ∉ I.sI := fun h ↦ (Finset.mem_erase.mp (hI.1 h)).1 rfl
  refine ⟨hS.1, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rcases hS.2.1 x hx y hy hne with hres | ⟨r', hr', hres⟩
    · exact Or.inl hres
    · rcases Finset.mem_image.mp (hF2 hr') with ⟨r, hr, rfl⟩
      exact Or.inr ⟨r, hr, (resolvesVec_forget_iff hG hSpec (hI.2.2.1 r hr) x y).mp hres⟩
  · intro r hr
    dsimp only [NiceCliqueTree.bag_forget] at r hr
    have htr_ext : ∀ b : Bool, extendErase v r b ∈ I₁.dInt →
        ∃ s ∈ S, traceVec G (c.bag.erase v) s = r := by
      intro b hb
      obtain ⟨s, hs, htr⟩ := hS.2.2.1 _ hb
      refine ⟨s, hs, ?_⟩
      obtain ⟨u₀, hu₀⟩ := hI.2.1 r hr
      dsimp only [NiceCliqueTree.bag_forget] at u₀ hu₀
      have hu₀_ne : u₀.1 ≠ v := (Finset.mem_erase.mp u₀.2).1
      have hmin_eq : distToSet G s ((c.bag.erase v : Finset V) : Set V) =
          distToSet G s (c.bag : Set V) := by
        apply le_antisymm
        · have hf := congrFun htr ⟨u₀.1, Finset.erase_subset v _ u₀.2⟩
          rw [extendErase_of_ne v _ _ _ hu₀_ne, hu₀, traceVec_eq_false_iff] at hf
          rw [← hf]; exact distToSet_le (Finset.mem_coe.mpr u₀.2)
        · refine le_distToSet (Finset.coe_nonempty.mpr hf_ne)
            fun u hu ↦ distToSet_le (G := G) (x := s)
              (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hu)))
      ext ⟨u, hu⟩
      have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
      have h := congrFun htr ⟨u, Finset.erase_subset v _ hu⟩
      rw [extendErase_of_ne v _ _ _ hu_ne] at h
      simp only [traceVec_apply, hmin_eq] at h ⊢
      exact h
    rcases hF3 r hr with h1 | h2 | ⟨rfl, h3⟩
    · exact htr_ext false h1
    · exact htr_ext true h2
    · obtain ⟨s, hs, htr⟩ := hS.2.2.1 _ h3
      refine ⟨s, hs, ?_⟩
      have hall : ∀ u : ↥(c.bag.erase v),
          G.dist s u.1 = distToSet G s (c.bag : Set V) + 1 := by
        intro u
        have hu_ne : u.1 ≠ v := (Finset.mem_erase.mp u.2).1
        have h := congrFun htr ⟨u.1, Finset.erase_subset v _ u.2⟩
        rw [extendErase_of_ne v _ _ _ hu_ne] at h
        have hd := dist_eq_distToSet_add_traceVec hG hKcl_c hc_ne s
          ⟨u.1, Finset.erase_subset v _ u.2⟩
        rw [h] at hd; simpa using hd
      have hmin_eq : distToSet G s ((c.bag.erase v : Finset V) : Set V) =
          distToSet G s (c.bag : Set V) + 1 := by
        have ⟨u, hu⟩ := hf_ne
        apply le_antisymm
        · rw [← hall ⟨u, hu⟩]; exact distToSet_le (Finset.mem_coe.mpr hu)
        · refine le_distToSet (Finset.coe_nonempty.mpr hf_ne)
            fun w hw ↦ le_of_eq (hall ⟨w, Finset.mem_coe.mp hw⟩).symm
      change traceVec G (c.bag.erase v) s = fun _ ↦ false
      ext ⟨u, hu⟩
      rw [traceVec_eq_false_iff, hmin_eq]
      exact hall ⟨u, hu⟩
  · intro pq hpq x hx hxp y hy hyq
    dsimp only [NiceCliqueTree.bag_forget] at pq hpq hxp hyq
    obtain ⟨⟨x₀, -, hdx₀, hx₀p⟩, ⟨y₀, -, hdy₀, hy₀q⟩⟩ := hI.2.2.2.2 pq hpq
    dsimp only [NiceCliqueTree.bag_forget] at hdx₀ hx₀p hdy₀ hy₀q
    have hdx2 : distToSet G x ((c.bag.erase v : Finset V) : Set V) ≤ 2 := by
      rw [← vecMin_distVec hf_ne x, hxp, ← hx₀p, vecMin_distVec hf_ne]
      exact hdx₀
    have hdx2_c : distToSet G x (c.bag : Set V) ≤ 2 := by
      obtain ⟨w, hw, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := x)
        (Finset.coe_nonempty.mpr hf_ne)
      have hle := distToSet_le (G := G) (x := x)
        (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hw)))
      omega
    have hdy3 : distToSet G y ((c.bag.erase v : Finset V) : Set V) ≤ 3 := by
      have hdx₀' : vecMin (toNat4 pq.1) ≤ 2 := by
        rw [← hx₀p, vecMin_distVec hf_ne]; exact hdx₀
      rw [← vecMin_distVec hf_ne y, hyq, ← hy₀q, vecMin_distVec hf_ne]
      omega
    let p' : c.bag → Fin 4 := fun u ↦ ⟨G.dist x u.1, by
      have := dist_le_distToSet_add_one hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
        (x := x) (Finset.mem_coe.mpr u.2)
      omega⟩
    have hxp' : distVec G c.bag x = toNat4 p' := rfl
    have hp'_in : p' ∈ insideDist2 c :=
      (mem_insideDist2_iff hG hSpec_c p').mpr ⟨x, hx, hdx2_c, hxp'⟩
    have hp'_res : restrictVec (Finset.erase_subset v c.bag) p' = pq.1 := by
      ext ⟨u, hu⟩
      have h := congrFun hxp ⟨u, hu⟩
      exact h
    obtain ⟨hdvy, hdy_eq⟩ := forget_outer_dist_v hG hSpec hy
    have hyq' : distVec G c.bag y = toNat5 (forgetExtendOuter v c pq.2) := by
      have hmin : vecMin (toNat5 pq.2) =
          distToSet G y ((c.bag.erase v : Finset V) : Set V) := by
        rw [← hyq, vecMin_distVec hf_ne]
      ext ⟨u, hu⟩
      by_cases huv : u = v
      · subst huv
        simp only [distVec_apply, toNat5_apply, forgetExtendOuter, extendErase_apply, ↓reduceDIte]
        rw [hdvy, hmin, toFin5_val_of_le_four (by omega)]
      · simp only [distVec_apply, toNat5_apply, forgetExtendOuter, extendErase_apply, huv,
          ↓reduceDIte]
        exact congrFun hyq ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
    have h4 := hF4 pq hpq p' hp'_in hp'_res
    split_ifs at h4 with hclose
    · exact hS.2.2.2.1 _ h4 x hx hxp' y hy hyq'
    · obtain ⟨r', hr'⟩ := h4
      obtain ⟨s, hs, -⟩ := hS.2.2.1 r' hr'
      have hsep_ys : Separates G (c.bag : Set V) y s :=
        (hSpec_c.separates_of_mem_notMem (hS.1 hs) hy).symm
      have hdx_c : distToSet G x (c.bag : Set V) = vecMin (toNat4 p') := by
        rw [← hxp', vecMin_distVec hc_ne]
      have hdy_c : distToSet G y (c.bag : Set V) =
          vecMin (toNat5 (forgetExtendOuter v c pq.2)) := by
        rw [← hyq', vecMin_distVec hc_ne]
      have hlt := resolve_far_of_separates hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
        (x₁ := x) hsep_ys (by omega)
      exact ⟨s, Finset.mem_coe.mpr hs, ne_of_lt hlt⟩
  · change S ∩ c.bag.erase v = I.sI
    ext u
    simp only [Finset.mem_inter, Finset.mem_erase]
    have hS4_c : S ∩ c.bag = I₁.sI := hS.2.2.2.2
    rcases hF1 with h1 | h1
    · constructor
      · rintro ⟨huS, -, huK⟩
        have : u ∈ S ∩ c.bag := Finset.mem_inter.mpr ⟨huS, huK⟩
        rwa [hS4_c, h1] at this
      · intro hu
        have hu_in : u ∈ S ∩ c.bag := by rw [hS4_c, h1]; exact hu
        obtain ⟨huS, huK⟩ := Finset.mem_inter.mp hu_in
        exact ⟨huS, fun huv ↦ hv_not_SI (huv ▸ hu), huK⟩
    · constructor
      · rintro ⟨huS, hune, huK⟩
        have : u ∈ S ∩ c.bag := Finset.mem_inter.mpr ⟨huS, huK⟩
        rw [hS4_c, h1, Finset.mem_insert] at this
        exact this.resolve_left hune
      · intro hu
        have hu_in : u ∈ S ∩ c.bag := by rw [hS4_c, h1]; exact Finset.mem_insert_of_mem hu
        obtain ⟨huS, huK⟩ := Finset.mem_inter.mp hu_in
        exact ⟨huS, fun huv ↦ hv_not_SI (huv ▸ hu), huK⟩

/-- **Lemma `calcul_forget2` (`arXiv:2303.10646`, `main.tex:739-762`)**: if `S` solves `I` at
`NiceCliqueTree.forget v c`, then there exists a valid forget-compatible instance `I₁` at `c`
solved by `S`. -/
theorem exists_forgetCompat_of_isEMDSolution {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {I : EMDData (NiceCliqueTree.forget v c).bag} (hI : IsValidEMDInstance G (.forget v c) I)
    {S : Finset V} (hS : IsEMDSolution G (.forget v c) I S) :
    ∃ I₁ : EMDData c.bag, IsValidEMDInstance G c I₁ ∧ ForgetCompat v c I I₁ ∧
      IsEMDSolution G c I₁ S := by
  classical
  have hSpec_c := hSpec.forget_child
  have hf_ne : (c.bag.erase v).Nonempty := hSpec.1.bag_nonempty
  have hc_ne : c.bag.Nonempty := hSpec_c.1.bag_nonempty
  have hv_bag : v ∈ c.bag := hSpec.1.1
  have hKcl_c : G.IsClique (c.bag : Set V) := hSpec_c.1.bag_isClique
  let I₁ : EMDData c.bag :=
    ⟨S ∩ c.bag, traceSet G c.bag S, I.dExt.image (fun r ↦ extendErase v r true),
      childResolvedPairs G c S⟩
  have hSI_sub : I.sI ⊆ S ∩ c.bag := by
    rw [← hS.2.2.2.2, NiceCliqueTree.bag_forget]
    exact Finset.inter_subset_inter_left (Finset.erase_subset v c.bag)
  have hval : IsValidEMDInstance G c I₁ := by
    refine ⟨Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, -, rfl⟩
      exact isValidTrace_traceVec hc_ne s
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨r', hr', rfl⟩
      obtain ⟨u₀, hu₀⟩ := hI.2.2.1 r' hr'
      have hu₀_ne : u₀.1 ≠ v := (Finset.mem_erase.mp u₀.2).1
      exact ⟨⟨u₀.1, Finset.erase_subset v _ u₀.2⟩,
        by simp only [extendErase_apply, hu₀_ne, ↓reduceDIte]; exact hu₀⟩
    · rcases hI.2.2.2.1 with ⟨r, hr⟩ | hSI
      · exact Or.inl ⟨extendErase v r true, Finset.mem_image_of_mem _ hr⟩
      · exact Or.inr (hSI.mono hSI_sub)
    · intro pq hpq; have hf := mem_childResolvedPairs_iff.mp hpq; exact ⟨hf.1, hf.2.1⟩
  have hsol : IsEMDSolution G c I₁ S := by
    refine ⟨hS.1, ?_, ?_, ?_, rfl⟩
    · intro x hx y hy hne
      rcases hS.2.1 x hx y hy hne with hres | ⟨r, hr, hres⟩
      · exact Or.inl hres
      · exact Or.inr ⟨extendErase v r true, Finset.mem_image_of_mem _ hr,
          (resolvesVec_forget_iff hG hSpec (hI.2.2.1 r hr) x y).mpr hres⟩
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    · intro pq hpq; exact (mem_childResolvedPairs_iff.mp hpq).2.2
  have hcompat : ForgetCompat v c I I₁ := by
    refine ⟨?_, Finset.Subset.rfl, ?_, ?_⟩
    · by_cases hvS : v ∈ S
      · right
        ext u
        rw [← hS.2.2.2.2, NiceCliqueTree.bag_forget]
        simp only [I₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨huS, huK⟩
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr ⟨huS, huv, huK⟩
        · rintro (rfl | ⟨huS, -, huK⟩)
          · exact ⟨hvS, hv_bag⟩
          · exact ⟨huS, huK⟩
      · left
        ext u
        rw [← hS.2.2.2.2, NiceCliqueTree.bag_forget]
        simp only [I₁, Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨huS, huK⟩ ↦ ⟨huS, fun huv ↦ hvS (huv ▸ huS), huK⟩,
          fun ⟨huS, _, huK⟩ ↦ ⟨huS, huK⟩⟩
    · -- (F3)
      intro r hr
      obtain ⟨s, hs, htr⟩ := hS.2.2.1 r hr
      by_cases hmin_eq : distToSet G s (c.bag : Set V) =
          distToSet G s ((c.bag.erase v : Finset V) : Set V)
      · have htr_eq : restrictVec (Finset.erase_subset v c.bag) (traceVec G c.bag s) = r := by
          rw [← htr]; ext ⟨u, hu⟩
          simp [restrictVec_apply, traceVec_apply, NiceCliqueTree.bag_forget, hmin_eq]
        cases hval_v : traceVec G c.bag s ⟨v, hv_bag⟩ with
        | false =>
          left
          refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
          ext ⟨u, hu⟩
          by_cases huv : u = v
          · subst huv; simp [extendErase_apply, hval_v]
          · simp only [extendErase_apply, huv, ↓reduceDIte]
            exact congrFun htr_eq ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
        | true =>
          right; left
          refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
          ext ⟨u, hu⟩
          by_cases huv : u = v
          · subst huv; simp [extendErase_apply, hval_v]
          · simp only [extendErase_apply, huv, ↓reduceDIte]
            exact congrFun htr_eq ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
      · have hle_c : distToSet G s (c.bag : Set V) ≤
            distToSet G s ((c.bag.erase v : Finset V) : Set V) :=
          le_distToSet (Finset.coe_nonempty.mpr hf_ne)
            fun u hu ↦ distToSet_le (G := G) (x := s)
              (Finset.mem_coe.mpr (Finset.erase_subset v c.bag (Finset.mem_coe.mp hu)))
        have hlt_c : distToSet G s (c.bag : Set V) <
            distToSet G s ((c.bag.erase v : Finset V) : Set V) := lt_of_le_of_ne hle_c hmin_eq
        have hall_gt : ∀ u : ↥(c.bag.erase v),
            G.dist s u.1 = distToSet G s (c.bag : Set V) + 1 := by
          intro u
          have h1 := distToSet_le (G := G) (x := s) (Finset.mem_coe.mpr u.2)
          have h2 := dist_le_distToSet_add_one hG hKcl_c (Finset.coe_nonempty.mpr hc_ne)
            (x := s) (Finset.mem_coe.mpr (Finset.erase_subset v _ u.2))
          omega
        have hdv : G.dist s v = distToSet G s (c.bag : Set V) := by
          obtain ⟨w, hw, hweq⟩ := exists_mem_dist_eq_distToSet (G := G) (x := s)
            (Finset.coe_nonempty.mpr hc_ne)
          by_cases hwv : w = v
          · rwa [← hwv]
          · have h1 := hall_gt ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_coe.mp hw⟩⟩
            dsimp only at h1; omega
        have hd_er : distToSet G s ((c.bag.erase v : Finset V) : Set V) =
            distToSet G s (c.bag : Set V) + 1 := by
          have ⟨u, hu⟩ := hf_ne
          apply le_antisymm
          · rw [← hall_gt ⟨u, hu⟩]; exact distToSet_le (Finset.mem_coe.mpr hu)
          · refine le_distToSet (Finset.coe_nonempty.mpr hf_ne)
              fun w hw ↦ le_of_eq (hall_gt ⟨w, Finset.mem_coe.mp hw⟩).symm
        right; right
        constructor
        · rw [← htr]
          change traceVec G (c.bag.erase v) s = fun _ ↦ false
          ext ⟨u, hu⟩
          rw [traceVec_eq_false_iff, hd_er]
          exact hall_gt ⟨u, hu⟩
        · refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
          ext ⟨u, hu⟩
          by_cases huv : u = v
          · subst huv; simp [extendErase_apply, traceVec_eq_false_iff, hdv]
          · simp only [extendErase_apply, huv, ↓reduceDIte, traceVec_eq_true_iff]
            have h := hall_gt ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
            dsimp only at h; omega
    · -- (F4)
      intro pq hpq p' hp'_in hp'_res
      obtain ⟨x₀, hx₀, hdx₀, hx₀p'⟩ := (mem_insideDist2_iff hG hSpec_c p').mp hp'_in
      obtain ⟨⟨x₁, -, hdx₁, hx₁p⟩, ⟨y₀, hy₀, hdy₀, hy₀q⟩⟩ := hI.2.2.2.2 pq hpq
      dsimp only [NiceCliqueTree.bag_forget] at hdx₁ hx₁p hdy₀ hy₀q
      obtain ⟨hdvy₀, hdy₀_eq⟩ := forget_outer_dist_v hG hSpec hy₀
      have hdy₀3 : distToSet G y₀ ((c.bag.erase v : Finset V) : Set V) ≤ 3 := by
        have : vecMin (toNat4 pq.1) ≤ 2 := by
          rw [← hx₁p, vecMin_distVec hf_ne]; exact hdx₁
        omega
      have hy₀q' : distVec G c.bag y₀ = toNat5 (forgetExtendOuter v c pq.2) := by
        have hmin : vecMin (toNat5 pq.2) =
            distToSet G y₀ ((c.bag.erase v : Finset V) : Set V) := by
          rw [← hy₀q, vecMin_distVec hf_ne]
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv
          simp only [distVec_apply, toNat5_apply, forgetExtendOuter, extendErase_apply, ↓reduceDIte]
          rw [hdvy₀, hmin, toFin5_val_of_le_four (by omega)]
        · simp only [distVec_apply, toNat5_apply, forgetExtendOuter, extendErase_apply, huv,
            ↓reduceDIte]
          exact congrFun hy₀q ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
      have hx₀p : distVec G (c.bag.erase v) x₀ = toNat4 pq.1 := by
        ext ⟨u, hu⟩
        have h1 := congrFun hx₀p' ⟨u, Finset.erase_subset v _ hu⟩
        have h2 := congrFun hp'_res ⟨u, hu⟩
        simp only [distVec_apply, toNat4_apply, restrictVec_apply] at h1 h2 ⊢
        rw [h1, h2]
      split_ifs with hclose
      · refine mem_childResolvedPairs_iff.mpr ⟨⟨x₀, hx₀, hdx₀, hx₀p'⟩,
          ⟨y₀, hy₀, by rwa [← vecMin_distVec hc_ne y₀, hy₀q'], hy₀q'⟩, ?_⟩
        intro x hx hxp' y hy hyq'
        have hxp : distVec G (c.bag.erase v) x = toNat4 pq.1 := by
          ext ⟨u, hu⟩
          have h1 := congrFun hxp' ⟨u, Finset.erase_subset v _ hu⟩
          have h2 := congrFun hp'_res ⟨u, hu⟩
          simp only [distVec_apply, toNat4_apply, restrictVec_apply] at h1 h2 ⊢
          rw [h1, h2]
        have hyq : distVec G (c.bag.erase v) y = toNat5 pq.2 := by
          ext ⟨u, hu⟩
          have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
          have h1 := congrFun hyq' ⟨u, Finset.erase_subset v _ hu⟩
          simpa [distVec_apply, toNat5_apply, forgetExtendOuter, extendErase_apply, hu_ne] using h1
        exact hS.2.2.2.1 pq hpq x hx hxp y hy hyq
      · obtain ⟨s, hs, -⟩ := hS.2.2.2.1 pq hpq x₀ hx₀ hx₀p y₀ hy₀ hy₀q
        exact ⟨traceVec G c.bag s, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hs)⟩
  exact ⟨I₁, hval, hcompat, hsol⟩

/-- **Lemma `node_forget_main` (`arXiv:2303.10646`, `main.tex:702-706`)**: exact forget-node
recurrence for the extended metric dimension. -/
theorem emdDim_forget_eq {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.forget v c))
    {I : EMDData (NiceCliqueTree.forget v c).bag} (hI : IsValidEMDInstance G (.forget v c) I) :
    emdDim G (.forget v c) I =
      ⨅ (I₁ : EMDData c.bag) (_ : IsValidEMDInstance G c I₁ ∧ ForgetCompat v c I I₁),
        emdDim G c I₁ := by
  apply le_antisymm
  · refine le_iInf₂ fun I₁ ⟨_, hc⟩ ↦ ?_
    by_cases htop : emdDim G c I₁ = ⊤
    · simp [htop]
    · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
      rw [← hcard]
      exact emdDim_le_of_isEMDSolution (isEMDSolution_forget_of_compat hG hSpec hI hc hS)
  · by_cases htop : emdDim G (.forget v c) I = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨S, hS, hcard⟩ := exists_isEMDSolution_card_eq_emdDim htop
      obtain ⟨I₁, hval₁, hc, hsol₁⟩ := exists_forgetCompat_of_isEMDSolution hG hSpec hI hS
      rw [← hcard]
      exact (iInf_le _ I₁).trans ((iInf_le _ ⟨hval₁, hc⟩).trans (emdDim_le_of_isEMDSolution hsol₁))

end ForgetDP

end Papers.arxiv_2303_10646
