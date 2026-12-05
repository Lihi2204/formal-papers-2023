module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10320.Defs
public import Papers.arxiv_2309_10320.TreePeeling


import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Branch Gluing and Block Structure of the $q$-Bipartite Laplacian

This module formalizes the multi-branch tree gluing `attachBranches` and its block
decomposition from Remark `remark: understanding` in Jana (arXiv:2309.10320):

1. `attachBranches`, tree preservation (`attachBranches_isTree`), and tree distances.
2. Flattening equivalence `branchFinEquiv` and `attachBranchesBipartition`.
3. Block decomposition of `qSignedDegVec` and `qBipartiteLaplacian` under `attachBranches`
   (`qSignedDegVec_attachBranches_l`, `qBipartiteLaplacian_attachBranches`).
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix
/-! ### Private Algebraic, Alternating-Sign, and Walk-Lifting Helpers -/

section Helpers

private lemma qDeg_add {R : Type*} [CommRing R] (q : R) (d m : ℕ) :
    qDeg q (d + m) = qDeg q d + (m : R) * q ^ 2 := by
  rw [qDeg_def, qDeg_def, Nat.cast_add]; ring

private noncomputable def altSign {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (u v : V) : ℤ := by
  classical exact if IsOddAltPath G M u v then 1 else if IsEvenAltPath G M u v then -1 else 0

private lemma altSign_comm {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (u v : V) :
    altSign G M u v = altSign G M v u := by
  classical simp [altSign, isOddAltPath_comm, isEvenAltPath_comm]

private lemma altSign_of_not_isAltPath {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    {u v : V} (h : ¬IsAltPath G M u v) : altSign G M u v = 0 := by
  classical simp [altSign, mt IsOddAltPath.isAltPath h, mt IsEvenAltPath.isAltPath h]

private lemma altSign_congr {V W : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {G' : SimpleGraph W} {M' : G'.Subgraph} {u v : V} {u' v' : W}
    (ho : IsOddAltPath G M u v ↔ IsOddAltPath G' M' u' v')
    (he : IsEvenAltPath G M u v ↔ IsEvenAltPath G' M' u' v') :
    altSign G M u v = altSign G' M' u' v' := by
  classical
  simp only [altSign]
  by_cases ho1 : IsOddAltPath G M u v
  · simp [ho1, ho.mp ho1]
  · by_cases he1 : IsEvenAltPath G M u v
    · simp [ho1, he1, mt ho.mpr ho1, he.mp he1]
    · simp [ho1, he1, mt ho.mpr ho1, mt he.mpr he1]

private lemma altSign_of_isAltPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (M : T.Subgraph) {u v : V} (h : IsAltPath T M u v) :
    altSign T M u v = (-1 : ℤ) ^ (((hT.uniquePath u v).length - 1) / 2) := by
  classical
  obtain ⟨k, hk⟩ := ((isAltPath_isTree_iff hT M u v).mp h).2.1
  rw [show ((hT.uniquePath u v).length - 1) / 2 = k by omega, altSign]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have ho := (isOddAltPath_isTree_iff hT M u v).mpr ⟨h, ⟨m, by omega⟩⟩
    simp only [ho, ↓reduceIte]; exact (Even.neg_one_pow ⟨m, hm⟩).symm
  · have he := (isEvenAltPath_isTree_iff hT M u v).mpr ⟨h, ⟨m + 1, by omega⟩⟩
    have hno : ¬IsOddAltPath T M u v :=
      fun ho ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT M u v ⟨he, ho⟩
    simp only [hno, he, ↓reduceIte]; exact (Odd.neg_one_pow ⟨m, hm⟩).symm

private lemma qSignedDegVec_eq_altSign_l {V S : Type*} [CommRing S] {p : ℕ}
    (T : SimpleGraph V) (B : StandardBipartition T p) (q : S) {v : V}
    (hv : v ∈ Set.range B.l) (i : Fin p) :
    qSignedDegVec T B q v i =
      (altSign T B.matching v (B.r i) : S) * qDeg q (T.neighborSet (B.r i)).ncard := by
  classical rw [qSignedDegVec_apply_of_mem_l T B q hv i, altSign]; split_ifs <;> simp

private lemma qSignedDegVec_eq_altSign_r {V S : Type*} [CommRing S] {p : ℕ}
    (T : SimpleGraph V) (B : StandardBipartition T p) (q : S) {v : V}
    (hv : v ∈ Set.range B.r) (i : Fin p) :
    qSignedDegVec T B q v i =
      (altSign T B.matching v (B.l i) : S) * qDeg q (T.neighborSet (B.l i)).ncard := by
  classical rw [qSignedDegVec_apply_of_mem_r T B q hv i, altSign]; split_ifs <;> simp

private lemma qBipartiteLaplacian_eq_altSign {V S : Type*} [CommRing S] {p : ℕ}
    (T : SimpleGraph V) (B : StandardBipartition T p) (q : S) {i j : Fin p}
    (hne : i ≠ j) (hnadj : ¬T.Adj (B.r i) (B.l j)) :
    qBipartiteLaplacian T B q i j =
      (altSign T B.matching (B.r i) (B.l j) : S) *
        (qDeg q (T.neighborSet (B.r i)).ncard * qDeg q (T.neighborSet (B.l j)).ncard) := by
  classical
  rw [altSign]; split_ifs with ho he
  · rw [qBipartiteLaplacian_apply_of_odd T B q hne ho]; simp
  · rw [qBipartiteLaplacian_apply_of_even T B q hne ho he]; simp
  · have hna : ¬IsAltPath T B.matching (B.r i) (B.l j) :=
      fun h ↦ (isEvenAltPath_or_isOddAltPath_of_isAltPath h).elim he ho
    rw [qBipartiteLaplacian_apply_of_else T B q hne hna hnadj]; simp

private lemma dist_eq_length_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : T.dist u v = (hT.uniquePath u v).length := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  rw [← hqlen, ← hT.uniquePath_eq_of_isPath hq]

private lemma walk_map_getVert {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) {a b : V} (p : H.Walk a b) (i : ℕ) : (p.map f).getVert i = f (p.getVert i) := by
  induction p generalizing i with | nil => rfl | cons _ _ ih => cases i <;> [rfl; exact ih _]

private lemma liftWalk_of_range {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hrel : ∀ u v : V, G.Adj (f u) (f v) → H.Adj u v)
    {x y : W} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ Set.range f)
    {a b : V} (ha : x = f a) (hb : y = f b) : ∃ q : H.Walk a b, q.map f = w.copy ha hb := by
  induction w generalizing a with
  | nil => subst ha; cases hf hb; exact ⟨.nil, rfl⟩
  | @cons _ y₁ _ hadj w ih =>
    subst ha
    obtain ⟨c, hc⟩ := hw y₁ (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ w.start_mem_support)
    subst hc
    obtain ⟨q, hq⟩ := ih
      (fun u hu ↦ hw u (Walk.support_cons hadj w ▸ List.mem_cons_of_mem _ hu)) rfl hb
    subst hb; exact ⟨.cons (hrel a c hadj) q, congrArg (Walk.cons hadj) hq⟩

private lemma no_cycle_of_range {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (hH : H.IsAcyclic) (f : H →g G) (hf : Function.Injective f)
    (hrel : ∀ u v : V, G.Adj (f u) (f v) → H.Adj u v) {a : V} (c : G.Walk (f a) (f a))
    (hc : c.IsCycle) (hrange : ∀ z ∈ c.support, z ∈ Set.range f) : False := by
  obtain ⟨q, hq⟩ := liftWalk_of_range f hf hrel c hrange rfl rfl
  have hnd : q.support.tail.Nodup := by
    have h1 : (q.map f).support.tail.Nodup := hq ▸ hc.support_nodup
    rw [Walk.support_map, ← List.map_tail] at h1; exact List.Nodup.of_map _ h1
  refine hH q ⟨⟨((hq ▸ hc.isTrail) : (q.map f).IsTrail).of_map, fun hn ↦ ?_⟩, hnd⟩
  have hnil : (q.map f).Nil := by simpa using hn
  rw [hq] at hnil; exact hc.not_nil hnil

private lemma altPath_lift_congr {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {M_H : H.Subgraph} {M_G : G.Subgraph} (hom : H →g G) (hf : Function.Injective hom)
    (hrel : ∀ u v : V, G.Adj (hom u) (hom v) → H.Adj u v)
    (hM : ∀ u v : V, M_G.Adj (hom u) (hom v) ↔ M_H.Adj u v) {a b : V}
    (hrange : ∀ {q : G.Walk (hom a) (hom b)}, q.IsPath → ∀ z ∈ q.support, z ∈ Set.range hom) :
    (IsAltPath G M_G (hom a) (hom b) ↔ IsAltPath H M_H a b) ∧
    (IsEvenAltPath G M_G (hom a) (hom b) ↔ IsEvenAltPath H M_H a b) ∧
    (IsOddAltPath G M_G (hom a) (hom b) ↔ IsOddAltPath H M_H a b) := by
  have hP : ∀ P : ℕ → Prop, (∃ q : G.Walk (hom a) (hom b), q.IsPath ∧ ¬q.Nil ∧ Odd q.length ∧
      (∀ i < q.length, M_G.Adj (q.getVert i) (q.getVert (i + 1)) ↔ Even i) ∧ P q.length) ↔
      (∃ r : H.Walk a b, r.IsPath ∧ ¬r.Nil ∧ Odd r.length ∧
        (∀ i < r.length, M_H.Adj (r.getVert i) (r.getVert (i + 1)) ↔ Even i) ∧ P r.length) := by
    intro P; refine ⟨fun ⟨q, hq, hnil, hodd, halt, hPq⟩ ↦ ?_,
        fun ⟨r, hr, hnil, hodd, halt, hPr⟩ ↦ ?_⟩
    · obtain ⟨r, hr⟩ := liftWalk_of_range hom hf hrel q (hrange hq) rfl rfl
      have hlen : r.length = q.length := by simpa using congrArg Walk.length hr
      refine ⟨r, (by simpa [hr] using hq : (r.map hom).IsPath).of_map,
        fun hn ↦ hnil (Walk.length_eq_zero_iff.mp (by rw [← hlen]; simp [hn])),
        hlen ▸ hodd, fun i hi ↦ ?_, hlen ▸ hPq⟩
      have hget : ∀ t, q.getVert t = hom (r.getVert t) := fun t ↦ by
        rw [show q.getVert t = (r.map hom).getVert t from by rw [hr]; rfl, walk_map_getVert]
      have hs := halt i (hlen ▸ hi); rwa [hget i, hget (i + 1), hM] at hs
    · refine ⟨r.map hom, hr.map hf,
        fun hn ↦ hnil (Walk.length_eq_zero_iff.mp (by simpa using Walk.length_eq_zero_iff.mpr hn)),
        by simpa using hodd, fun i hi ↦ ?_, by simpa using hPr⟩
      simp only [Walk.length_map] at hi; rw [walk_map_getVert, walk_map_getVert, hM]
      exact halt i hi
  rw [isAltPath_def, isAltPath_def, isEvenAltPath_def, isEvenAltPath_def,
    isOddAltPath_def, isOddAltPath_def]
  refine ⟨⟨fun ⟨q, a1, a2, a3, a4⟩ ↦ ?_, fun ⟨r, a1, a2, a3, a4⟩ ↦ ?_⟩,
    hP (fun n ↦ Even ((n + 1) / 2)), hP (fun n ↦ Odd ((n + 1) / 2))⟩
  · obtain ⟨r, b1, b2, b3, b4, _⟩ := (hP (fun _ ↦ True)).mp ⟨q, a1, a2, a3, a4, trivial⟩
    exact ⟨r, b1, b2, b3, b4⟩
  · obtain ⟨q, b1, b2, b3, b4, _⟩ := (hP (fun _ ↦ True)).mpr ⟨r, a1, a2, a3, a4, trivial⟩
    exact ⟨q, b1, b2, b3, b4⟩

end Helpers

/-! ### 1. Multi-Branch Gluing (`attachBranches`, `F_j`, and `remark: understanding`) -/

section AttachBranches

/-- Attach `m` branch graphs `T_br i` at `r_br i` to `v₁` in `T₁`. -/
def attachBranches {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i) :
    SimpleGraph (V₁ ⊕ (i : Fin m) × V_br i) where
  Adj x y := match x, y with
    | .inl a, .inl b => T₁.Adj a b
    | .inl a, .inr ⟨i, b⟩ => a = v₁ ∧ b = r_br i
    | .inr ⟨i, a⟩, .inl b => a = r_br i ∧ b = v₁
    | .inr ⟨i, a⟩, .inr ⟨j, b⟩ => ∃ h : i = j, (T_br j).Adj (h ▸ a) b
  symm := ⟨by
    rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
    exacts [h.symm, ⟨h.2, h.1⟩, ⟨h.2, h.1⟩, by rcases h with ⟨rfl, hab⟩; exact ⟨rfl, hab.symm⟩]⟩
  loopless := ⟨by
    rintro (a | ⟨i, a⟩) h
    · exact T₁.loopless.irrefl a h
    · rcases h with ⟨h', haa⟩; cases h'; exact (T_br i).loopless.irrefl a haa⟩

section AttachBranchesAdj
variable {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
variable (T₁ : SimpleGraph V₁) (v₁ : V₁)
variable (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i)

@[simp, grind =] theorem attachBranches_adj_inl_inl (a b : V₁) :
    (attachBranches T₁ v₁ T_br r_br).Adj (.inl a) (.inl b) ↔ T₁.Adj a b := by rfl

@[simp, grind =] theorem attachBranches_adj_inl_inr (a : V₁) (i : Fin m) (b : V_br i) :
    (attachBranches T₁ v₁ T_br r_br).Adj (.inl a) (.inr ⟨i, b⟩) ↔ a = v₁ ∧ b = r_br i := by rfl

@[simp, grind =] theorem attachBranches_adj_inr_inl (i : Fin m) (a : V_br i) (b : V₁) :
    (attachBranches T₁ v₁ T_br r_br).Adj (.inr ⟨i, a⟩) (.inl b) ↔ a = r_br i ∧ b = v₁ := by rfl

@[simp, grind =] theorem attachBranches_adj_inr_inr_same (i : Fin m) (a b : V_br i) :
    (attachBranches T₁ v₁ T_br r_br).Adj (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) ↔ (T_br i).Adj a b :=
  ⟨fun ⟨h, hab⟩ ↦ by cases h; exact hab, fun hab ↦ ⟨rfl, hab⟩⟩

theorem attachBranches_not_adj_inr_inr_of_ne {i j : Fin m} (hne : i ≠ j)
    (a : V_br i) (b : V_br j) :
    ¬(attachBranches T₁ v₁ T_br r_br).Adj (.inr ⟨i, a⟩) (.inr ⟨j, b⟩) := fun ⟨h, _⟩ ↦ hne h

end AttachBranchesAdj

section AttachBranchesBridges
variable {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
variable {T₁ : SimpleGraph V₁} {v₁ : V₁}
variable {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} {r_br : ∀ i : Fin m, V_br i}

private abbrev attachBranchesInlHom (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i) :
    T₁ →g attachBranches T₁ v₁ T_br r_br := ⟨Sum.inl, fun h ↦ h⟩

private abbrev attachBranchesInrHom (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i) (j : Fin m) :
    T_br j →g attachBranches T₁ v₁ T_br r_br := ⟨fun c ↦ .inr ⟨j, c⟩, fun h ↦ ⟨rfl, h⟩⟩

private lemma attachBranchesInr_inj (i : Fin m) :
    Function.Injective (fun b : V_br i ↦ (Sum.inr ⟨i, b⟩ : V₁ ⊕ (t : Fin m) × V_br t)) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

private def inBranch (i : Fin m) : V₁ ⊕ (t : Fin m) × V_br t → Prop
  | .inl _ => False | .inr ⟨j, _⟩ => j = i

private lemma attachBranches_bridge_exit (i : Fin m) {x y : V₁ ⊕ (t : Fin m) × V_br t}
    (w : (attachBranches T₁ v₁ T_br r_br).Walk x y) (hx : inBranch i x) (hy : ¬inBranch i y) :
    s(.inl v₁, .inr ⟨i, r_br i⟩) ∈ w.edges := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x₀ y' _ hadj w ih =>
    rcases x₀ with a | ⟨j, a⟩; · simp [inBranch] at hx
    · have hj : j = i := hx; subst hj
      rcases y' with b | ⟨k, b⟩
      · obtain ⟨rfl, rfl⟩ := (attachBranches_adj_inr_inl T₁ v₁ T_br r_br j a b).mp hadj
        simp [Sym2.eq_swap]
      · obtain ⟨rfl, _⟩ := hadj; exact List.mem_cons_of_mem _ (ih rfl hy)

private lemma attachBranches_bridge_enter (i : Fin m) {x y : V₁ ⊕ (t : Fin m) × V_br t}
    (w : (attachBranches T₁ v₁ T_br r_br).Walk x y) (hx : ¬inBranch i x) (hy : inBranch i y) :
    s(.inl v₁, .inr ⟨i, r_br i⟩) ∈ w.edges := by
  simpa using attachBranches_bridge_exit i w.reverse hy hx

private lemma attachBranches_isTrail_inl_inl_mem_range {a b : V₁}
    {q : (attachBranches T₁ v₁ T_br r_br).Walk (.inl a) (.inl b)} (hq : q.IsTrail) :
    ∀ z ∈ q.support, z ∈ Set.range (Sum.inl : V₁ → V₁ ⊕ (t : Fin m) × V_br t) := by
  classical
  rintro (c | ⟨i, c⟩) hc; · exact ⟨c, rfl⟩
  · have hed := hq.edges_nodup; rw [← q.take_spec hc, Walk.edges_append] at hed
    exact ((List.disjoint_of_nodup_append hed)
      (attachBranches_bridge_enter i (q.takeUntil (.inr ⟨i, c⟩) hc) (by simp [inBranch]) rfl)
      (attachBranches_bridge_exit i (q.dropUntil (.inr ⟨i, c⟩) hc) rfl (by simp [inBranch]))).elim

private lemma attachBranches_isTrail_inr_inr_mem_range (i : Fin m) {a b : V_br i}
    {q : (attachBranches T₁ v₁ T_br r_br).Walk (.inr ⟨i, a⟩) (.inr ⟨i, b⟩)} (hq : q.IsTrail) :
    ∀ z ∈ q.support, z ∈ Set.range
      (fun c : V_br i ↦ (Sum.inr ⟨i, c⟩ : V₁ ⊕ (t : Fin m) × V_br t)) := by
  classical
  intro z hz
  by_cases hzi : inBranch i z
  · rcases z with c | ⟨j, c⟩; · simp [inBranch] at hzi
    · have hj : j = i := hzi; subst hj; exact ⟨c, rfl⟩
  · have hed := hq.edges_nodup; rw [← q.take_spec hz, Walk.edges_append] at hed
    exact ((List.disjoint_of_nodup_append hed)
      (attachBranches_bridge_exit i (q.takeUntil z hz) rfl hzi)
      (attachBranches_bridge_enter i (q.dropUntil z hz) hzi rfl)).elim

end AttachBranchesBridges

/-- Multi-branch gluing of trees produces a tree. -/
theorem attachBranches_isTree {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) :
    (attachBranches T₁ v₁ T_br r_br).IsTree := by
  have : Nonempty (V₁ ⊕ (i : Fin m) × V_br i) := ⟨.inl v₁⟩
  have hreach : ∀ x, (attachBranches T₁ v₁ T_br r_br).Reachable x (.inl v₁) := by
    rintro (a | ⟨i, b⟩)
    · exact (hT₁.connected a v₁).map (attachBranchesInlHom T₁ v₁ T_br r_br)
    · exact (((hT_br i).connected b (r_br i)).map (attachBranchesInrHom T₁ v₁ T_br r_br i)).trans
        (Adj.reachable (by simp : (attachBranches T₁ v₁ T_br r_br).Adj
          (.inr ⟨i, r_br i⟩) (.inl v₁)))
  refine ⟨⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩, fun x c hc ↦ ?_⟩
  rcases x with a | ⟨i, b⟩
  · exact no_cycle_of_range hT₁.isAcyclic (attachBranchesInlHom T₁ v₁ T_br r_br) Sum.inl_injective
      (fun _ _ h ↦ h) c hc (attachBranches_isTrail_inl_inl_mem_range hc.isTrail)
  · exact no_cycle_of_range (hT_br i).isAcyclic (attachBranchesInrHom T₁ v₁ T_br r_br i)
      (attachBranchesInr_inj i)
      (fun _ _ h ↦ (attachBranches_adj_inr_inr_same T₁ v₁ T_br r_br i _ _).mp h)
      c hc (attachBranches_isTrail_inr_inr_mem_range i hc.isTrail)

private lemma attachBranches_dist_eq_of_isPath {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) {x y : V₁ ⊕ (t : Fin m) × V_br t}
    (p : (attachBranches T₁ v₁ T_br r_br).Walk x y) (hp : p.IsPath) :
    (attachBranches T₁ v₁ T_br r_br).dist x y = p.length := by
  have hG := attachBranches_isTree hT₁ v₁ hT_br r_br
  rw [dist_eq_length_uniquePath hG, ← hG.uniquePath_eq_of_isPath hp]

private def attachBranchesBridgeWalk {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i)
    {a : V₁} {j : Fin m} {b : V_br j} (p₁w : T₁.Walk a v₁) (p₂w : (T_br j).Walk (r_br j) b) :
    (attachBranches T₁ v₁ T_br r_br).Walk (.inl a) (.inr ⟨j, b⟩) :=
  (p₁w.map (attachBranchesInlHom T₁ v₁ T_br r_br)).append
    (.cons ((attachBranches_adj_inl_inr T₁ v₁ T_br r_br v₁ j (r_br j)).mpr ⟨rfl, rfl⟩)
      (p₂w.map (attachBranchesInrHom T₁ v₁ T_br r_br j)))

private lemma attachBranchesBridgeWalk_spec {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    (T₁ : SimpleGraph V₁) (v₁ : V₁)
    (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i)
    {a : V₁} {j : Fin m} {b : V_br j}
    {p₁w : T₁.Walk a v₁} {p₂w : (T_br j).Walk (r_br j) b}
    (hp₁ : p₁w.IsPath) (hp₂ : p₂w.IsPath) :
    let w := attachBranchesBridgeWalk T₁ v₁ T_br r_br p₁w p₂w
    w.IsPath ∧ w.length = p₁w.length + 1 + p₂w.length ∧
      (∀ t ≤ p₁w.length, w.getVert t = .inl (p₁w.getVert t)) ∧
      (∀ s, w.getVert (p₁w.length + 1 + s) = .inr ⟨j, p₂w.getVert s⟩) := by
  refine ⟨?_, by
    dsimp only [attachBranchesBridgeWalk]
    rw [Walk.length_append, Walk.length_cons, Walk.length_map, Walk.length_map]; omega,
    fun t ht ↦ ?_, fun s ↦ ?_⟩
  · rw [Walk.isPath_def]
    simp only [attachBranchesBridgeWalk, Walk.support_append, Walk.support_cons,
      List.tail_cons, Walk.support_map]
    refine List.nodup_append.mpr ⟨hp₁.support_nodup.map Sum.inl_injective,
      hp₂.support_nodup.map (attachBranchesInr_inj j), fun x hx y hy hxy ↦ ?_⟩
    simp only [List.mem_map] at hx hy; obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
    simp at hxy
  · dsimp only [attachBranchesBridgeWalk]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [Walk.getVert_append, ite_eq_left_iff.mpr (by rw [Walk.length_map]; omega)]
      exact walk_map_getVert (attachBranchesInlHom T₁ v₁ T_br r_br) p₁w t
    · rw [Walk.getVert_append, ite_eq_right_iff.mpr (by rw [Walk.length_map]; omega),
        Walk.length_map, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]; rfl
  · dsimp only [attachBranchesBridgeWalk]
    rw [Walk.getVert_append, ite_eq_right_iff.mpr (by rw [Walk.length_map]; omega),
      Walk.length_map, show p₁w.length + 1 + s - p₁w.length = s + 1 by omega]
    exact walk_map_getVert (attachBranchesInrHom T₁ v₁ T_br r_br j) p₂w s

theorem attachBranches_dist_inl_inl {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) (a b : V₁) :
    (attachBranches T₁ v₁ T_br r_br).dist (.inl a) (.inl b) = T₁.dist a b := by
  obtain ⟨p, hp, hplen⟩ := hT₁.connected.exists_path_of_dist a b
  exact (attachBranches_dist_eq_of_isPath hT₁ v₁ hT_br r_br
    (p.map (attachBranchesInlHom T₁ v₁ T_br r_br)) (hp.map Sum.inl_injective)).trans
    (by simpa using hplen)

theorem attachBranches_dist_inr_inr_same {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) (i : Fin m) (a b : V_br i) :
    (attachBranches T₁ v₁ T_br r_br).dist (.inr ⟨i, a⟩) (.inr ⟨i, b⟩) = (T_br i).dist a b := by
  obtain ⟨p, hp, hplen⟩ := (hT_br i).connected.exists_path_of_dist a b
  exact (attachBranches_dist_eq_of_isPath hT₁ v₁ hT_br r_br
    (p.map (attachBranchesInrHom T₁ v₁ T_br r_br i)) (hp.map (attachBranchesInr_inj i))).trans
    (by simpa using hplen)

theorem attachBranches_dist_inl_inr {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) (a : V₁) (i : Fin m) (b : V_br i) :
    (attachBranches T₁ v₁ T_br r_br).dist (.inl a) (.inr ⟨i, b⟩) =
      T₁.dist a v₁ + 1 + (T_br i).dist (r_br i) b := by
  obtain ⟨p₁, hp₁, hp₁len⟩ := hT₁.connected.exists_path_of_dist a v₁
  obtain ⟨p₂, hp₂, hp₂len⟩ := (hT_br i).connected.exists_path_of_dist (r_br i) b
  obtain ⟨hwp, hwlen, _⟩ := attachBranchesBridgeWalk_spec T₁ v₁ T_br r_br hp₁ hp₂
  rw [attachBranches_dist_eq_of_isPath hT₁ v₁ hT_br r_br _ hwp, hwlen, hp₁len, hp₂len]

theorem attachBranches_dist_inr_inl {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (v₁ : V₁)
    {T_br : ∀ i : Fin m, SimpleGraph (V_br i)} (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (r_br : ∀ i : Fin m, V_br i) (i : Fin m) (b : V_br i) (a : V₁) :
    (attachBranches T₁ v₁ T_br r_br).dist (.inr ⟨i, b⟩) (.inl a) =
      T₁.dist a v₁ + 1 + (T_br i).dist (r_br i) b :=
  SimpleGraph.dist_comm.trans (attachBranches_dist_inl_inr hT₁ v₁ hT_br r_br a i b)

section AttachBranchesNeighbors
variable {V₁ : Type*} {m : ℕ} {V_br : Fin m → Type*}
variable (T₁ : SimpleGraph V₁) (v₁ : V₁)
variable (T_br : ∀ i : Fin m, SimpleGraph (V_br i)) (r_br : ∀ i : Fin m, V_br i)

private lemma ncard_attachBranches_neighborSet_inl_of_ne {a : V₁} (ha : a ≠ v₁) :
    ((attachBranches T₁ v₁ T_br r_br).neighborSet (.inl a)).ncard = (T₁.neighborSet a).ncard := by
  have hs : (attachBranches T₁ v₁ T_br r_br).neighborSet (.inl a) =
      Sum.inl '' T₁.neighborSet a := by ext (x | ⟨j, y⟩) <;> simp [ha]
  rw [hs, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_attachBranches_neighborSet_inl_self [Finite V₁] :
    ((attachBranches T₁ v₁ T_br r_br).neighborSet (.inl v₁)).ncard =
      (T₁.neighborSet v₁).ncard + m := by
  let f : Fin m → V₁ ⊕ (t : Fin m) × V_br t := fun i ↦ .inr ⟨i, r_br i⟩
  have hf : Function.Injective f := fun _ _ h ↦ (Sigma.mk.inj (Sum.inr.inj h)).1
  have hs : (attachBranches T₁ v₁ T_br r_br).neighborSet (.inl v₁) =
      Sum.inl '' T₁.neighborSet v₁ ∪ f '' Set.univ := by
    ext (x | ⟨j, y⟩); · simp [f]
    · simp only [mem_neighborSet, attachBranches_adj_inl_inr, true_and, Set.mem_union,
        Set.mem_image, reduceCtorEq, and_false, exists_false, false_or, Set.mem_univ, true_and, f]
      exact ⟨fun hy ↦ ⟨j, hy ▸ rfl⟩, fun ⟨i, hi⟩ ↦ by
        rcases Sigma.mk.inj (Sum.inr.inj hi) with ⟨rfl, hy⟩; exact (eq_of_heq hy).symm⟩
  have hdisj : Disjoint (Sum.inl '' T₁.neighborSet v₁) (f '' Set.univ) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, hx⟩ ⟨_, _, hy⟩ ↦ by rw [← hx] at hy; simp [f] at hy
  rw [hs, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]

private lemma ncard_attachBranches_neighborSet_inr_of_ne (i : Fin m) {b : V_br i}
    (hb : b ≠ r_br i) :
    ((attachBranches T₁ v₁ T_br r_br).neighborSet (.inr ⟨i, b⟩)).ncard =
      ((T_br i).neighborSet b).ncard := by
  have hs : (attachBranches T₁ v₁ T_br r_br).neighborSet (.inr ⟨i, b⟩) =
      (fun y ↦ Sum.inr ⟨i, y⟩) '' (T_br i).neighborSet b := by
    ext (x | ⟨j, y⟩); · simp [hb]
    · refine ⟨fun ⟨h, hy⟩ ↦ by cases h; exact ⟨y, hy, rfl⟩, fun ⟨c, hc, h⟩ ↦ ?_⟩
      rcases Sigma.mk.inj (Sum.inr.inj h) with ⟨rfl, hc'⟩; cases eq_of_heq hc'; exact ⟨rfl, hc⟩
  rw [hs, Set.ncard_image_of_injective _ (attachBranchesInr_inj i)]

private lemma ncard_attachBranches_neighborSet_inr_self (i : Fin m) [Finite (V_br i)] :
    ((attachBranches T₁ v₁ T_br r_br).neighborSet (.inr ⟨i, r_br i⟩)).ncard =
      ((T_br i).neighborSet (r_br i)).ncard + 1 := by
  have hs : (attachBranches T₁ v₁ T_br r_br).neighborSet (.inr ⟨i, r_br i⟩) =
      insert (.inl v₁) ((fun y ↦ Sum.inr ⟨i, y⟩) '' (T_br i).neighborSet (r_br i)) := by
    ext (x | ⟨j, y⟩); · simp [eq_comm]
    · simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image, reduceCtorEq, false_or]
      refine ⟨fun ⟨h, hy⟩ ↦ by cases h; exact ⟨y, hy, rfl⟩, fun ⟨c, hc, h⟩ ↦ ?_⟩
      rcases Sigma.mk.inj (Sum.inr.inj h) with ⟨rfl, hc'⟩; cases eq_of_heq hc'; exact ⟨rfl, hc⟩
  rw [hs, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ (attachBranchesInr_inj i)]

end AttachBranchesNeighbors

/-- Index equivalence flattening `Fin p₁ ⊕ (i : Fin m) × Fin (p_br i)` to
`Fin (p₁ + ∑ i, p_br i)`. -/
def branchFinEquiv (p₁ : ℕ) {m : ℕ} (p_br : Fin m → ℕ) :
    Fin p₁ ⊕ ((i : Fin m) × Fin (p_br i)) ≃ Fin (p₁ + ∑ i : Fin m, p_br i) :=
  (Equiv.sumCongr (Equiv.refl (Fin p₁)) finSigmaFinEquiv).trans finSumFinEquiv

theorem branchFinEquiv_val_inl (p₁ : ℕ) {m : ℕ} (p_br : Fin m → ℕ) (i : Fin p₁) :
    (branchFinEquiv p₁ p_br (.inl i)).val = i.val := by simp [branchFinEquiv]

theorem branchFinEquiv_val_inr (p₁ : ℕ) {m : ℕ} (p_br : Fin m → ℕ)
    (a : Fin m) (b : Fin (p_br a)) :
    (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)).val =
      p₁ + (∑ t : Fin a.val, p_br (Fin.castLE a.isLt.le t)) + b.val := by
  simp only [branchFinEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd, finSigmaFinEquiv_apply]; omega

private lemma attachBranches_mem_range_aux {V₁ : Type*} {p₁ m : ℕ} {V_br : Fin m → Type*}
    {p_br : Fin m → ℕ} (f₁ : Fin p₁ → V₁) (f_br : ∀ i : Fin m, Fin (p_br i) → V_br i)
    (x : V₁ ⊕ (i : Fin m) × V_br i) :
    x ∈ Set.range (Sum.elim (Sum.inl ∘ f₁)
        (fun y : (i : Fin m) × Fin (p_br i) ↦ Sum.inr ⟨y.1, f_br y.1 y.2⟩) ∘
        (branchFinEquiv p₁ p_br).symm) ↔
      match x with | .inl v => v ∈ Set.range f₁ | .inr ⟨a, w⟩ => w ∈ Set.range (f_br a) := by
  rw [(branchFinEquiv p₁ p_br).symm.surjective.range_comp]
  rcases x with v | ⟨a, w⟩
  · refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨.inl i, by simp [hi]⟩⟩
    rcases s with i | ⟨_, _⟩; exacts [⟨i, Sum.inl.inj hs⟩, by simp at hs]
  · refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨.inr ⟨a, b⟩, by simp [hb]⟩⟩
    rcases s with _ | ⟨a', b⟩; · simp at hs
    · rcases Sigma.mk.inj (Sum.inr.inj hs) with ⟨rfl, hw⟩; exact ⟨b, eq_of_heq hw⟩

/-- Canonical standard bipartition of `attachBranches` indexed via `branchFinEquiv`. -/
noncomputable def attachBranchesBipartition {V₁ : Type*} {p₁ m : ℕ} {V_br : Fin m → Type*}
    {p_br : Fin m → ℕ} {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) :
    StandardBipartition
      (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
      (p₁ + ∑ i : Fin m, p_br i) where
  l := Sum.elim (Sum.inl ∘ B₁.l)
    (fun x : (i : Fin m) × Fin (p_br i) ↦ Sum.inr ⟨x.1, (B_br x.1).l x.2⟩) ∘
    (branchFinEquiv p₁ p_br).symm
  r := Sum.elim (Sum.inl ∘ B₁.r)
    (fun x : (i : Fin m) × Fin (p_br i) ↦ Sum.inr ⟨x.1, (B_br x.1).r x.2⟩) ∘
    (branchFinEquiv p₁ p_br).symm
  bij := by
    let eBij : Fin (p₁ + ∑ i, p_br i) ⊕ Fin (p₁ + ∑ i, p_br i) ≃ V₁ ⊕ (i : Fin m) × V_br i :=
      (Equiv.sumCongr (branchFinEquiv p₁ p_br).symm (branchFinEquiv p₁ p_br).symm).trans
        ((Equiv.sumSumSumComm (Fin p₁) ((i : Fin m) × Fin (p_br i))
            (Fin p₁) ((i : Fin m) × Fin (p_br i))).trans
          (Equiv.sumCongr B₁.equiv
            ((Equiv.sigmaSumDistrib (fun i ↦ Fin (p_br i)) (fun i ↦ Fin (p_br i))).symm.trans
              (Equiv.sigmaCongrRight fun i ↦ (B_br i).equiv))))
    have hbij : Sum.elim
        (Sum.elim (Sum.inl ∘ B₁.l)
          (fun x : (i : Fin m) × Fin (p_br i) ↦ Sum.inr ⟨x.1, (B_br x.1).l x.2⟩) ∘
          (branchFinEquiv p₁ p_br).symm)
        (Sum.elim (Sum.inl ∘ B₁.r)
          (fun x : (i : Fin m) × Fin (p_br i) ↦ Sum.inr ⟨x.1, (B_br x.1).r x.2⟩) ∘
          (branchFinEquiv p₁ p_br).symm) = eBij := by
      ext s; rcases s with x | x <;>
        obtain ⟨i | ⟨a, b⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x <;> simp [eBij, Sigma.map]
    exact hbij ▸ eBij.bijective
  isBipartiteWith := by
    have hml := attachBranches_mem_range_aux B₁.l (fun i ↦ (B_br i).l)
    have hmr := attachBranches_mem_range_aux B₁.r (fun i ↦ (B_br i).r)
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro (v | ⟨a, w⟩) hl hr
      · exact Set.disjoint_left.mp B₁.disjoint_range ((hml _).mp hl) ((hmr _).mp hr)
      · exact Set.disjoint_left.mp (B_br a).disjoint_range ((hml _).mp hl) ((hmr _).mp hr)
    · rintro (u | ⟨a, u⟩) (v | ⟨b, v⟩) huv
      · rcases B₁.isBipartiteWith.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        exacts [Or.inl ⟨(hml _).mpr hu, (hmr _).mpr hv⟩,
          Or.inr ⟨(hmr _).mpr hu, (hml _).mpr hv⟩]
      · obtain ⟨rfl, rfl⟩ := huv
        exact Or.inl ⟨(hml _).mpr (B₁.l_mem_range_l k₁),
          (hmr _).mpr ((B_br b).r_mem_range_r ⟨0, hp_br b⟩)⟩
      · obtain ⟨rfl, rfl⟩ := huv
        exact Or.inr ⟨(hmr _).mpr ((B_br a).r_mem_range_r ⟨0, hp_br a⟩),
          (hml _).mpr (B₁.l_mem_range_l k₁)⟩
      · rcases huv with ⟨rfl, huv⟩
        rcases (B_br a).isBipartiteWith.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        exacts [Or.inl ⟨(hml _).mpr hu, (hmr _).mpr hv⟩,
          Or.inr ⟨(hmr _).mpr hu, (hml _).mpr hv⟩]
  adj_diag x := by
    obtain ⟨i | ⟨a, b⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        attachBranches_adj_inl_inl]; exact B₁.adj_diag i
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact ⟨rfl, (B_br a).adj_diag b⟩

section AttachBranchesAPI
variable {V₁ : Type*} {p₁ m : ℕ} {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
variable {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}

@[simp, grind =] theorem attachBranchesBipartition_l_inl (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (i : Fin p₁) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).l (branchFinEquiv p₁ p_br (.inl i)) =
      .inl (B₁.l i) := by
  dsimp [attachBranchesBipartition]; simp

@[simp, grind =] theorem attachBranchesBipartition_l_inr (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : Fin m) (b : Fin (p_br a)) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).l (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)) =
      .inr ⟨a, (B_br a).l b⟩ := by
  dsimp [attachBranchesBipartition]; simp

@[simp, grind =] theorem attachBranchesBipartition_r_inl (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (i : Fin p₁) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).r (branchFinEquiv p₁ p_br (.inl i)) =
      .inl (B₁.r i) := by
  dsimp [attachBranchesBipartition]; simp

@[simp, grind =] theorem attachBranchesBipartition_r_inr (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : Fin m) (b : Fin (p_br a)) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).r (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)) =
      .inr ⟨a, (B_br a).r b⟩ := by
  dsimp [attachBranchesBipartition]; simp

section PrivateAPI
variable (B₁ : StandardBipartition T₁ p₁)
variable (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
variable (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i)

private lemma attachBranchesBipartition_matching_adj_inl_inl (a b : V₁) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).matching.Adj (.inl a) (.inl b) ↔
      B₁.matching.Adj a b := by
  rw [StandardBipartition.matching_adj_iff, StandardBipartition.matching_adj_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨branchFinEquiv p₁ p_br (.inl i), by simpa using hi⟩⟩
  obtain ⟨i | ⟨_, _⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x
  · simp only [attachBranchesBipartition_l_inl, attachBranchesBipartition_r_inl,
      Sum.inl.injEq] at hx; exact ⟨i, hx⟩
  · simp at hx

private lemma attachBranchesBipartition_matching_adj_inr_inr_same (a : Fin m) (u v : V_br a) :
    (attachBranchesBipartition B₁ B_br k₁ hp_br).matching.Adj (.inr ⟨a, u⟩) (.inr ⟨a, v⟩) ↔
      (B_br a).matching.Adj u v := by
  rw [StandardBipartition.matching_adj_iff, StandardBipartition.matching_adj_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_,
    fun ⟨b, hb⟩ ↦ ⟨branchFinEquiv p₁ p_br (.inr ⟨a, b⟩), by simpa using hb⟩⟩
  obtain ⟨i | ⟨a', b⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective x; · simp at hx
  · simp only [attachBranchesBipartition_l_inr, attachBranchesBipartition_r_inr] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases Sigma.mk.inj (Sum.inr.inj h1) with ⟨rfl, hu⟩ <;>
      rcases Sigma.mk.inj (Sum.inr.inj h2) with ⟨_, hv⟩
    exacts [⟨b, Or.inl ⟨eq_of_heq hu, eq_of_heq hv⟩⟩, ⟨b, Or.inr ⟨eq_of_heq hu, eq_of_heq hv⟩⟩]

private lemma not_attachBranchesBipartition_matching_adj_inl_inr
    (a : V₁) (x : (i : Fin m) × V_br i) :
    ¬(attachBranchesBipartition B₁ B_br k₁ hp_br).matching.Adj (.inl a) (.inr x) := by
  rw [StandardBipartition.matching_adj_iff]; rintro ⟨s, hs⟩
  obtain ⟨i | ⟨c, d⟩, rfl⟩ := (branchFinEquiv p₁ p_br).surjective s <;> simp at hs

private lemma not_attachBranchesBipartition_matching_adj_inr_inl
    (x : (i : Fin m) × V_br i) (b : V₁) :
    ¬(attachBranchesBipartition B₁ B_br k₁ hp_br).matching.Adj (.inr x) (.inl b) :=
  fun h ↦ not_attachBranchesBipartition_matching_adj_inl_inr B₁ B_br k₁ hp_br b x h.symm

end PrivateAPI

end AttachBranchesAPI

section AlternatingAttachBranches
variable {V₁ : Type*} {p₁ m : ℕ} {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
variable {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}

private lemma attachBranches_alt_inl_inl (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a b : V₁) :
    (IsAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inl a) (.inl b) ↔
      IsAltPath T₁ B₁.matching a b) ∧
    (IsEvenAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inl a) (.inl b) ↔
      IsEvenAltPath T₁ B₁.matching a b) ∧
    (IsOddAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inl a) (.inl b) ↔
      IsOddAltPath T₁ B₁.matching a b) :=
  altPath_lift_congr (attachBranchesInlHom T₁ (B₁.l k₁) T_br _) Sum.inl_injective (fun _ _ h ↦ h)
    (attachBranchesBipartition_matching_adj_inl_inl B₁ B_br k₁ hp_br)
    (fun hq ↦ attachBranches_isTrail_inl_inl_mem_range hq.isTrail)

private lemma attachBranches_alt_inr_inr_same (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : Fin m) (u v : V_br a) :
    (IsAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inr ⟨a, u⟩) (.inr ⟨a, v⟩) ↔
      IsAltPath (T_br a) (B_br a).matching u v) ∧
    (IsEvenAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inr ⟨a, u⟩) (.inr ⟨a, v⟩) ↔
      IsEvenAltPath (T_br a) (B_br a).matching u v) ∧
    (IsOddAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inr ⟨a, u⟩) (.inr ⟨a, v⟩) ↔
      IsOddAltPath (T_br a) (B_br a).matching u v) :=
  altPath_lift_congr (attachBranchesInrHom T₁ (B₁.l k₁) T_br _ a) (attachBranchesInr_inj a)
    (fun _ _ h ↦ (attachBranches_adj_inr_inr_same _ _ _ _ a _ _).mp h)
    (attachBranchesBipartition_matching_adj_inr_inr_same B₁ B_br k₁ hp_br a)
    (fun hq ↦ attachBranches_isTrail_inr_inr_mem_range a hq.isTrail)

private lemma not_attachBranches_isAltPath_inr_of_not_inBranch
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : Fin m) (j : Fin (p_br a))
    {y : V₁ ⊕ (t : Fin m) × V_br t} (hy : ¬inBranch a y) :
    ¬IsAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
      (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inr ⟨a, (B_br a).r j⟩) y := by
  let r_br := fun i : Fin m ↦ (B_br i).r ⟨0, hp_br i⟩
  let B := attachBranchesBipartition B₁ B_br k₁ hp_br
  rw [isAltPath_def]; rintro ⟨q, _, _, _, halt⟩
  have hmemr : (.inr ⟨a, (B_br a).r j⟩ : V₁ ⊕ (t : Fin m) × V_br t) ∈ Set.range B.r :=
    ⟨branchFinEquiv p₁ p_br (.inr ⟨a, j⟩), attachBranchesBipartition_r_inr B₁ B_br k₁ hp_br a j⟩
  have hpar : ∀ t ≤ q.length,
      (Even t → q.getVert t ∈ Set.range B.r) ∧ (Odd t → q.getVert t ∈ Set.range B.l) := by
    intro t ht; induction t with
    | zero => simpa using hmemr
    | succ s ih =>
      obtain ⟨ihE, ihO⟩ := ih (Nat.le_of_succ_le ht); have hadj := q.adj_getVert_succ ht
      exact ⟨fun h ↦ B.isBipartiteWith.mem_of_mem_adj (ihO (by simpa [Nat.even_add_one] using h))
          hadj,
        fun h ↦ B.isBipartiteWith.mem_of_mem_adj' (ihE (by simpa [Nat.odd_add_one] using h))
          hadj.symm⟩
  have hex : ∃ t < q.length, inBranch a (q.getVert t) ∧ ¬inBranch a (q.getVert (t + 1)) := by
    by_contra! hno
    have hkeep : ∀ t ≤ q.length, inBranch a (q.getVert t) := fun t ht ↦ by
      induction t with
      | zero => simp [inBranch]
      | succ s ih => exact hno s (by omega) (ih (by omega))
    exact hy (Walk.getVert_length q ▸ hkeep q.length le_rfl)
  obtain ⟨t, ht, htin, htout⟩ := hex; have hadj := q.adj_getVert_succ ht
  rcases hqt : q.getVert t with z | ⟨a', u⟩; · rw [hqt] at htin; simp [inBranch] at htin
  · rw [hqt] at htin; subst htin
    rcases hqt1 : q.getVert (t + 1) with b | ⟨a₂, w⟩
    · rw [hqt, hqt1] at hadj
      obtain ⟨rfl, rfl⟩ := (attachBranches_adj_inr_inl T₁ (B₁.l k₁) T_br r_br a' u b).mp hadj
      have hEv : Even t := by
        by_contra hno
        exact Set.disjoint_left.mp B.disjoint_range
          ((hpar t ht.le).2 (Nat.not_even_iff_odd.mp hno))
          ⟨branchFinEquiv p₁ p_br (.inr ⟨a', ⟨0, hp_br a'⟩⟩), by
            rw [attachBranchesBipartition_r_inr, ← hqt]⟩
      exact not_attachBranchesBipartition_matching_adj_inr_inl B₁ B_br k₁ hp_br
        ⟨a', r_br a'⟩ (B₁.l k₁) (hqt ▸ hqt1 ▸ (halt t ht).mpr hEv)
    · rw [hqt, hqt1] at hadj; obtain ⟨rfl, _⟩ := hadj; rw [hqt1] at htout; exact htout rfl

private lemma attachBranches_isAltPath_inl_inr_iff (hT₁ : T₁.IsTree)
    (hT_br : ∀ i : Fin m, (T_br i).IsTree) (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : V₁) (j : Fin m) (b : V_br j) :
    IsAltPath (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inl a) (.inr ⟨j, b⟩) ↔
      IsAltPath T₁ B₁.matching a (B₁.l k₁) ∧
        IsAltPath (T_br j) (B_br j).matching ((B_br j).r ⟨0, hp_br j⟩) b := by
  let r_br := fun i : Fin m ↦ (B_br i).r ⟨0, hp_br i⟩
  have hG := attachBranches_isTree hT₁ (B₁.l k₁) hT_br r_br
  rw [isAltPath_isTree_iff hG, isAltPath_isTree_iff hT₁, isAltPath_isTree_iff (hT_br j)]
  dsimp only
  set p₁w := hT₁.uniquePath a (B₁.l k₁); set p₂w := (hT_br j).uniquePath (r_br j) b
  obtain ⟨hqp, hlen, hget_le, hget_gt⟩ := attachBranchesBridgeWalk_spec T₁ (B₁.l k₁) T_br r_br
    (p₁w := p₁w) (p₂w := p₂w) (hT₁.uniquePath_isPath _ _) ((hT_br j).uniquePath_isPath _ _)
  rw [← hG.uniquePath_eq_of_isPath hqp]; constructor
  · rintro ⟨_, hqodd, hqalt⟩
    have hbr := hqalt p₁w.length (by rw [hlen]; omega)
    rw [hget_le p₁w.length le_rfl, Walk.getVert_length, hget_gt 0, Walk.getVert_zero] at hbr
    have hp₁odd : Odd p₁w.length := Nat.not_even_iff_odd.mp fun he ↦
      not_attachBranchesBipartition_matching_adj_inl_inr B₁ B_br k₁ hp_br (B₁.l k₁) ⟨j, r_br j⟩
        (hbr.mpr he)
    have hp₁e : Even (p₁w.length + 1) := by obtain ⟨c, hc⟩ := hp₁odd; exact ⟨c + 1, by omega⟩
    have hp₂odd : Odd p₂w.length := by
      rw [hlen, add_assoc, Nat.odd_add, add_comm 1 p₂w.length] at hqodd
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (hqodd.mp hp₁odd))
    refine ⟨⟨Walk.not_nil_iff_lt_length.mpr hp₁odd.pos, hp₁odd, fun i hi ↦ ?_⟩,
        ⟨Walk.not_nil_iff_lt_length.mpr hp₂odd.pos, hp₂odd, fun s hs ↦ ?_⟩⟩
    · have hi' := hqalt i (by rw [hlen]; omega)
      rwa [hget_le i hi.le, hget_le (i + 1) hi,
        attachBranchesBipartition_matching_adj_inl_inl] at hi'
    · have hs' := hqalt (p₁w.length + 1 + s) (by rw [hlen]; exact Nat.add_lt_add_left hs _)
      rw [hget_gt s, show p₁w.length + 1 + s + 1 = p₁w.length + 1 + (s + 1) by omega,
        hget_gt (s + 1), attachBranchesBipartition_matching_adj_inr_inr_same] at hs'
      simpa [Nat.even_add, hp₁e] using hs'
  · rintro ⟨⟨_, hp₁odd, hp₁alt⟩, ⟨_, hp₂odd, hp₂alt⟩⟩
    have hp₁e : Even (p₁w.length + 1) := by obtain ⟨c, hc⟩ := hp₁odd; exact ⟨c + 1, by omega⟩
    refine ⟨Walk.not_nil_iff_lt_length.mpr (by rw [hlen]; omega), ?_, fun t ht ↦ ?_⟩
    · rw [hlen, add_assoc, Nat.odd_add, add_comm 1 p₂w.length]
      exact ⟨fun _ ↦ Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hp₂odd), fun _ ↦ hp₁odd⟩
    · rw [hlen] at ht; rcases lt_trichotomy t p₁w.length with hlt | rfl | hgt
      · rw [hget_le t hlt.le, hget_le (t + 1) hlt, attachBranchesBipartition_matching_adj_inl_inl]
        exact hp₁alt t hlt
      · rw [hget_le p₁w.length le_rfl, Walk.getVert_length, hget_gt 0, Walk.getVert_zero]
        exact ⟨fun h ↦ (not_attachBranchesBipartition_matching_adj_inl_inr
            B₁ B_br k₁ hp_br (B₁.l k₁) ⟨j, r_br j⟩ h).elim,
          fun he ↦ (Nat.not_even_iff_odd.mpr hp₁odd he).elim⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = p₁w.length + 1 + s := ⟨t - (p₁w.length + 1), by omega⟩
        have hs : s < p₂w.length := by omega
        rw [hget_gt s, show p₁w.length + 1 + s + 1 = p₁w.length + 1 + (s + 1) by omega,
          hget_gt (s + 1), attachBranchesBipartition_matching_adj_inr_inr_same, hp₂alt s hs]
        simp [Nat.even_add, hp₁e]

private lemma altSign_attachBranches_inl_inr (hT₁ : T₁.IsTree)
    (hT_br : ∀ i : Fin m, (T_br i).IsTree) (B₁ : StandardBipartition T₁ p₁)
    (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (a : V₁) (j : Fin m) (b : V_br j) :
    altSign (attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩))
        (attachBranchesBipartition B₁ B_br k₁ hp_br).matching (.inl a) (.inr ⟨j, b⟩) =
      -(altSign T₁ B₁.matching (B₁.l k₁) a *
        altSign (T_br j) (B_br j).matching ((B_br j).r ⟨0, hp_br j⟩) b) := by
  let r_br := fun i : Fin m ↦ (B_br i).r ⟨0, hp_br i⟩
  let G := attachBranches T₁ (B₁.l k₁) T_br r_br
  let B := attachBranchesBipartition B₁ B_br k₁ hp_br
  have hG := attachBranches_isTree hT₁ (B₁.l k₁) hT_br r_br
  have hiff := attachBranches_isAltPath_inl_inr_iff hT₁ hT_br B₁ B_br k₁ hp_br a j b
  by_cases ha1 : IsAltPath T₁ B₁.matching a (B₁.l k₁)
  · by_cases ha2 : IsAltPath (T_br j) (B_br j).matching (r_br j) b
    · rw [altSign_of_isAltPath hG _ (hiff.mpr ⟨ha1, ha2⟩),
        altSign_of_isAltPath hT₁ _ ha1.symm, altSign_of_isAltPath (hT_br j) _ ha2]
      obtain ⟨c₁, hc₁⟩ := ((isAltPath_isTree_iff hT₁ _ _ _).mp ha1).2.1
      obtain ⟨c₂, hc₂⟩ := ((isAltPath_isTree_iff (hT_br j) _ _ _).mp ha2).2.1
      have hlen := attachBranches_dist_inl_inr hT₁ (B₁.l k₁) hT_br r_br a j b
      rw [dist_eq_length_uniquePath hG, dist_eq_length_uniquePath hT₁,
        dist_eq_length_uniquePath (hT_br j)] at hlen
      have hlen' : (hT₁.uniquePath (B₁.l k₁) a).length = (hT₁.uniquePath a (B₁.l k₁)).length := by
        rw [← dist_eq_length_uniquePath hT₁, ← dist_eq_length_uniquePath hT₁, SimpleGraph.dist_comm]
      rw [hlen',
        show ((hG.uniquePath (.inl a) (.inr ⟨j, b⟩)).length - 1) / 2 = c₁ + c₂ + 1 by omega,
        show ((hT₁.uniquePath a (B₁.l k₁)).length - 1) / 2 = c₁ by omega,
        show (((hT_br j).uniquePath (r_br j) b).length - 1) / 2 = c₂ by omega,
        pow_add, pow_add, pow_one]; ring
    · rw [altSign_of_not_isAltPath _ _ (fun h ↦ ha2 (hiff.mp h).2),
        altSign_of_not_isAltPath _ _ ha2, mul_zero, neg_zero]
  · rw [altSign_of_not_isAltPath _ _ (fun h ↦ ha1 (hiff.mp h).1),
      altSign_of_not_isAltPath _ _ (fun h ↦ ha1 h.symm), zero_mul, neg_zero]

end AlternatingAttachBranches

section AttachBranchesMatrices

/-- **Remark `remark: understanding` (a)**: `qSignedDegVec` at `B₁.l k₁` restricts to
`qSignedDegVec T₁ B₁ q (B₁.l k₁)` on `T₁` and `0` on all attached branches. -/
theorem qSignedDegVec_attachBranches_l {V₁ R : Type*} [CommRing R] {p₁ m : ℕ}
    {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
    {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
    (hT₁ : T₁.IsTree) (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (q : R) :
    let G := attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩)
    let B := attachBranchesBipartition B₁ B_br k₁ hp_br
    qSignedDegVec G B q (.inl (B₁.l k₁)) ∘ branchFinEquiv p₁ p_br =
      Sum.elim (qSignedDegVec T₁ B₁ q (B₁.l k₁)) 0 := by
  classical
  intro G B
  have hl_mem : (.inl (B₁.l k₁) : V₁ ⊕ (t : Fin m) × V_br t) ∈ Set.range B.l :=
    ⟨branchFinEquiv p₁ p_br (.inl k₁), attachBranchesBipartition_l_inl B₁ B_br k₁ hp_br k₁⟩
  ext (i | ⟨a, b⟩)
  · simp only [Function.comp_apply, Sum.elim_inl]
    rw [qSignedDegVec_apply_of_mem_l G B q hl_mem (branchFinEquiv p₁ p_br (.inl i)),
      qSignedDegVec_apply_of_mem_l T₁ B₁ q (B₁.l_mem_range_l k₁) i,
      attachBranchesBipartition_r_inl,
      ncard_attachBranches_neighborSet_inl_of_ne T₁ (B₁.l k₁) T_br _ (B₁.r_ne_l i k₁),
      (attachBranches_alt_inl_inl B₁ B_br k₁ hp_br _ _).2.2,
      (attachBranches_alt_inl_inl B₁ B_br k₁ hp_br _ _).2.1]
  · simp only [Function.comp_apply, Sum.elim_inr, Pi.zero_apply]
    refine qSignedDegVec_apply_of_mem_l_not_alt G B q hl_mem ?_
    rw [attachBranchesBipartition_r_inr,
      attachBranches_isAltPath_inl_inr_iff hT₁ hT_br B₁ B_br k₁ hp_br]
    simp

section PrivateBlocks
variable {V₁ R : Type*} [CommRing R] {p₁ m : ℕ} {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
variable {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
variable (B₁ : StandardBipartition T₁ p₁)
variable (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
variable (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (q : R)

private lemma qBipartiteLaplacian_attachBranches_inl_inl (hT₁ : T₁.IsTree) (i j : Fin p₁) :
    let G := attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩)
    let B := attachBranchesBipartition B₁ B_br k₁ hp_br
    qBipartiteLaplacian G B q (branchFinEquiv p₁ p_br (.inl i)) (branchFinEquiv p₁ p_br (.inl j)) =
      qBipartiteLaplacian T₁ B₁ q i j +
        (m : R) * q ^ 2 * (qSignedDegVec T₁ B₁ q (B₁.l k₁) i *
          (Pi.single k₁ (1 : R) : Fin p₁ → R) j) := by
  intro G B; have := Finite.of_equiv _ B₁.equiv
  have hri : (G.neighborSet (B.r (branchFinEquiv p₁ p_br (.inl i)))).ncard =
      (T₁.neighborSet (B₁.r i)).ncard := by
    rw [attachBranchesBipartition_r_inl]
    exact ncard_attachBranches_neighborSet_inl_of_ne T₁ (B₁.l k₁) T_br _ (B₁.r_ne_l i k₁)
  have hlj : qDeg q (G.neighborSet (B.l (branchFinEquiv p₁ p_br (.inl j)))).ncard =
      qDeg q (T₁.neighborSet (B₁.l j)).ncard + if j = k₁ then (m : R) * q ^ 2 else 0 := by
    by_cases hjk : j = k₁
    · subst hjk; simp [G, B, ncard_attachBranches_neighborSet_inl_self, qDeg_add]
    · simp [G, B, hjk, ncard_attachBranches_neighborSet_inl_of_ne T₁ (B₁.l k₁) T_br _
        (fun h ↦ hjk (B₁.l_injective h))]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hik : i = k₁
    · subst hik; have hodd := isOddAltPath_of_matching_adj ((B₁.matching_adj_l_r i i).mpr rfl)
      rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hri, hlj,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        qSignedDegVec_apply_of_mem_l_odd T₁ B₁ q (B₁.l_mem_range_l i) hodd, Pi.single_eq_same]
      ring
    · rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hri, hlj,
        ite_eq_right_iff.mpr (fun h ↦ (hik h).elim), add_zero, Pi.single_eq_of_ne hik,
        mul_zero, mul_zero, add_zero]
  · have hij' : branchFinEquiv p₁ p_br (.inl i) ≠ branchFinEquiv p₁ p_br (.inl j) :=
      fun h ↦ hij (Sum.inl.inj ((branchFinEquiv p₁ p_br).injective h))
    by_cases hadj : T₁.Adj (B₁.r i) (B₁.l j)
    · have hadj' : G.Adj (B.r (branchFinEquiv p₁ p_br (.inl i)))
          (B.l (branchFinEquiv p₁ p_br (.inl j))) := by simpa [G, B] using hadj
      have hna := isTree_not_isAltPath_of_adj_not_matching hT₁ hadj
        (by rw [B₁.matching_adj_r_l]; exact hij)
      have h0 : (m : R) * q ^ 2 * (qSignedDegVec T₁ B₁ q (B₁.l k₁) i *
          (Pi.single k₁ (1 : R) : Fin p₁ → R) j) = 0 := by
        by_cases hjk : j = k₁
        · subst hjk; rw [qSignedDegVec_apply_of_mem_l_not_alt T₁ B₁ q (B₁.l_mem_range_l j)
            (fun h ↦ hna h.symm), zero_mul, mul_zero]
        · simp [hjk]
      rw [isAcyclic_qBipartiteLaplacian_apply_of_adj_ne hT₁.isAcyclic B₁ q hij hadj,
        qBipartiteLaplacian_apply_of_adj_ne G B q hij' (fun h ↦ by
          rw [attachBranchesBipartition_r_inl, attachBranchesBipartition_l_inl,
            (attachBranches_alt_inl_inl B₁ B_br k₁ hp_br _ _).1] at h; exact hna h) hadj',
        h0, add_zero]
    · have hnadj' : ¬G.Adj (B.r (branchFinEquiv p₁ p_br (.inl i)))
          (B.l (branchFinEquiv p₁ p_br (.inl j))) := by simpa [G, B] using hadj
      have hsign : altSign G B.matching (B.r (branchFinEquiv p₁ p_br (.inl i)))
          (B.l (branchFinEquiv p₁ p_br (.inl j))) =
          altSign T₁ B₁.matching (B₁.r i) (B₁.l j) := by
        dsimp only [G, B]; rw [attachBranchesBipartition_r_inl, attachBranchesBipartition_l_inl]
        exact altSign_congr (attachBranches_alt_inl_inl B₁ B_br k₁ hp_br _ _).2.2
          (attachBranches_alt_inl_inl B₁ B_br k₁ hp_br _ _).2.1
      rw [qBipartiteLaplacian_eq_altSign G B q hij' hnadj',
        qBipartiteLaplacian_eq_altSign T₁ B₁ q hij hadj,
        qSignedDegVec_eq_altSign_l T₁ B₁ q (B₁.l_mem_range_l k₁) i,
        hsign, hri, hlj, altSign_comm T₁ B₁.matching (B₁.l k₁) (B₁.r i)]
      by_cases hjk : j = k₁
      · subst hjk; simp; ring
      · simp [hjk]

private lemma qBipartiteLaplacian_attachBranches_inr_inr_same (hT₁ : T₁.IsTree)
    (hT_br : ∀ i : Fin m, (T_br i).IsTree) (a : Fin m) (b₁ b₂ : Fin (p_br a)) :
    let j₀ : Fin (p_br a) := ⟨0, hp_br a⟩
    let G := attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩)
    let B := attachBranchesBipartition B₁ B_br k₁ hp_br
    qBipartiteLaplacian G B q (branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩))
        (branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩)) =
      qBipartiteLaplacian (T_br a) (B_br a) q b₁ b₂ +
        q ^ 2 * ((Pi.single j₀ (1 : R) : Fin (p_br a) → R) b₁ *
          qSignedDegVec (T_br a) (B_br a) q ((B_br a).r j₀) b₂) := by
  intro j₀ G B; have := Finite.of_equiv _ (B_br a).equiv
  have hG := attachBranches_isTree hT₁ (B₁.l k₁) hT_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩)
  have hlb : (G.neighborSet (B.l (branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩)))).ncard =
      ((T_br a).neighborSet ((B_br a).l b₂)).ncard := by
    rw [attachBranchesBipartition_l_inr]
    exact ncard_attachBranches_neighborSet_inr_of_ne T₁ (B₁.l k₁) T_br _ a ((B_br a).l_ne_r b₂ j₀)
  have hrb : qDeg q (G.neighborSet (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩)))).ncard =
      qDeg q ((T_br a).neighborSet ((B_br a).r b₁)).ncard + if b₁ = j₀ then q ^ 2 else 0 := by
    by_cases hb0 : b₁ = j₀
    · subst hb0; simp [G, B, j₀, ncard_attachBranches_neighborSet_inr_self, qDeg_succ]
    · dsimp only [G, B]
      rw [attachBranchesBipartition_r_inr,
        ncard_attachBranches_neighborSet_inr_of_ne T₁ (B₁.l k₁) T_br _ a
          (fun h ↦ hb0 ((B_br a).r_injective h)),
        ite_eq_right_iff.mpr (fun h ↦ (hb0 h).elim), add_zero]
  rcases eq_or_ne b₁ b₂ with rfl | hbb
  · by_cases hb0 : b₁ = j₀
    · subst hb0
      have hodd := isOddAltPath_of_matching_adj (((B_br a).matching_adj_r_l j₀ j₀).mpr rfl)
      rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hlb, hrb,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Pi.single_eq_same, one_mul,
        qSignedDegVec_apply_of_mem_r_odd (T_br a) (B_br a) q ((B_br a).r_mem_range_r j₀) hodd]
      ring
    · rw [qBipartiteLaplacian_apply_diag, qBipartiteLaplacian_apply_diag, hlb, hrb,
        ite_eq_right_iff.mpr (fun h ↦ (hb0 h).elim), add_zero, Pi.single_eq_of_ne hb0, zero_mul,
        mul_zero, add_zero]
  · have hne : branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩) ≠
        branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩) := fun h ↦
      hbb (eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((branchFinEquiv p₁ p_br).injective h))).2)
    by_cases hadj : (T_br a).Adj ((B_br a).r b₁) ((B_br a).l b₂)
    · have hadj' : G.Adj (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩)))
          (B.l (branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩))) := by
        simpa [G, B, attachBranches_adj_inr_inr_same] using hadj
      have h0 : q ^ 2 * ((Pi.single j₀ (1 : R) : Fin (p_br a) → R) b₁ *
          qSignedDegVec (T_br a) (B_br a) q ((B_br a).r j₀) b₂) = 0 := by
        by_cases hb0 : b₁ = j₀
        · subst hb0
          have hna := isTree_not_isAltPath_of_adj_not_matching (hT_br a) hadj
            (by rw [(B_br a).matching_adj_r_l]; exact hbb)
          rw [qSignedDegVec_apply_of_mem_r_not_alt (T_br a) (B_br a) q
            ((B_br a).r_mem_range_r j₀) hna, mul_zero, mul_zero]
        · simp [hb0]
      rw [isAcyclic_qBipartiteLaplacian_apply_of_adj_ne hG.isAcyclic B q hne hadj',
        isAcyclic_qBipartiteLaplacian_apply_of_adj_ne (hT_br a).isAcyclic (B_br a) q hbb hadj,
        h0, add_zero]
    · have hnadj' : ¬G.Adj (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩)))
          (B.l (branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩))) := by
        simpa [G, B, attachBranches_adj_inr_inr_same] using hadj
      have hsign : altSign G B.matching (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b₁⟩)))
          (B.l (branchFinEquiv p₁ p_br (.inr ⟨a, b₂⟩))) =
          altSign (T_br a) (B_br a).matching ((B_br a).r b₁) ((B_br a).l b₂) := by
        dsimp only [G, B]; rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inr]
        exact altSign_congr (attachBranches_alt_inr_inr_same B₁ B_br k₁ hp_br a _ _).2.2
          (attachBranches_alt_inr_inr_same B₁ B_br k₁ hp_br a _ _).2.1
      rw [qBipartiteLaplacian_eq_altSign G B q hne hnadj',
        qBipartiteLaplacian_eq_altSign (T_br a) (B_br a) q hbb hadj,
        qSignedDegVec_eq_altSign_r (T_br a) (B_br a) q ((B_br a).r_mem_range_r j₀) b₂,
        hsign, hlb, hrb]
      by_cases hb0 : b₁ = j₀
      · subst hb0; simp; ring
      · simp [hb0]

end PrivateBlocks

/-- **Remark `remark: understanding` (b)**: full `(m + 1) × (m + 1)` block
decomposition of `qBipartiteLaplacian` for `attachBranches`. -/
theorem qBipartiteLaplacian_attachBranches {V₁ R : Type*} [CommRing R] {p₁ m : ℕ}
    {V_br : Fin m → Type*} {p_br : Fin m → ℕ}
    {T₁ : SimpleGraph V₁} {T_br : ∀ i : Fin m, SimpleGraph (V_br i)}
    (hT₁ : T₁.IsTree) (hT_br : ∀ i : Fin m, (T_br i).IsTree)
    (B₁ : StandardBipartition T₁ p₁) (B_br : ∀ i : Fin m, StandardBipartition (T_br i) (p_br i))
    (k₁ : Fin p₁) (hp_br : ∀ i : Fin m, 0 < p_br i) (q : R) :
    let G := attachBranches T₁ (B₁.l k₁) T_br (fun i ↦ (B_br i).r ⟨0, hp_br i⟩)
    let B := attachBranchesBipartition B₁ B_br k₁ hp_br
    let M := (qBipartiteLaplacian G B q).submatrix (branchFinEquiv p₁ p_br) (branchFinEquiv p₁ p_br)
    (M.submatrix Sum.inl Sum.inl = qBipartiteLaplacian T₁ B₁ q +
      ((m : R) * q ^ 2) • Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁)) (Pi.single k₁ 1)) ∧
    (∀ a : Fin m, M.submatrix Sum.inl (fun b ↦ Sum.inr ⟨a, b⟩) =
      -Matrix.vecMulVec (qSignedDegVec T₁ B₁ q (B₁.l k₁))
        (qSignedDegVec (T_br a) (B_br a) q ((B_br a).r ⟨0, hp_br a⟩))) ∧
    (∀ a : Fin m, M.submatrix (fun b ↦ Sum.inr ⟨a, b⟩) Sum.inl =
      -q ^ 2 • Matrix.vecMulVec (Pi.single ⟨0, hp_br a⟩ 1) (Pi.single k₁ 1)) ∧
    (∀ a : Fin m, M.submatrix (fun b ↦ Sum.inr ⟨a, b⟩) (fun b ↦ Sum.inr ⟨a, b⟩) =
      qBipartiteLaplacian (T_br a) (B_br a) q +
        q ^ 2 • Matrix.vecMulVec (Pi.single ⟨0, hp_br a⟩ 1)
          (qSignedDegVec (T_br a) (B_br a) q ((B_br a).r ⟨0, hp_br a⟩))) ∧
    (∀ {a₁ a₂ : Fin m}, a₁ ≠ a₂ →
      M.submatrix (fun b ↦ Sum.inr ⟨a₁, b⟩) (fun b ↦ Sum.inr ⟨a₂, b⟩) = 0) := by
  intro G B M; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact qBipartiteLaplacian_attachBranches_inl_inl B₁ B_br k₁ hp_br q hT₁ i j
  · intro a; ext i b
    simp only [M, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.vecMulVec_apply]
    have hne : branchFinEquiv p₁ p_br (.inl i) ≠ branchFinEquiv p₁ p_br (.inr ⟨a, b⟩) := fun h ↦ by
      cases (branchFinEquiv p₁ p_br).injective h
    have hnadj : ¬G.Adj (B.r (branchFinEquiv p₁ p_br (.inl i)))
        (B.l (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩))) := by
      rw [attachBranchesBipartition_r_inl, attachBranchesBipartition_l_inr,
        attachBranches_adj_inl_inr]; exact fun h ↦ B₁.r_ne_l i k₁ h.1
    rw [qBipartiteLaplacian_eq_altSign G B q hne hnadj,
      attachBranchesBipartition_r_inl, attachBranchesBipartition_l_inr,
      ncard_attachBranches_neighborSet_inl_of_ne T₁ (B₁.l k₁) T_br _ (B₁.r_ne_l i k₁),
      ncard_attachBranches_neighborSet_inr_of_ne T₁ (B₁.l k₁) T_br _ a
        ((B_br a).l_ne_r b ⟨0, hp_br a⟩),
      qSignedDegVec_eq_altSign_l T₁ B₁ q (B₁.l_mem_range_l k₁) i,
      qSignedDegVec_eq_altSign_r (T_br a) (B_br a) q ((B_br a).r_mem_range_r ⟨0, hp_br a⟩) b,
      altSign_attachBranches_inl_inr hT₁ hT_br B₁ B_br k₁ hp_br]
    push_cast; ring
  · intro a; ext b j
    simp only [M, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, neg_mul]
    let j₀ : Fin (p_br a) := ⟨0, hp_br a⟩
    have hne : branchFinEquiv p₁ p_br (.inr ⟨a, b⟩) ≠ branchFinEquiv p₁ p_br (.inl j) := fun h ↦ by
      cases (branchFinEquiv p₁ p_br).injective h
    have hnalt : ¬IsAltPath G B.matching (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)))
        (B.l (branchFinEquiv p₁ p_br (.inl j))) := by
      rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inl]
      exact not_attachBranches_isAltPath_inr_of_not_inBranch B₁ B_br k₁ hp_br a b
        (by simp [inBranch])
    by_cases h : b = j₀ ∧ j = k₁
    · have hadj : G.Adj (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, j₀⟩)))
          (B.l (branchFinEquiv p₁ p_br (.inl k₁))) := by
        rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inl,
          attachBranches_adj_inr_inl]; exact ⟨rfl, rfl⟩
      rw [h.1, h.2, qBipartiteLaplacian_apply_of_adj_ne G B q (h.1 ▸ h.2 ▸ hne) (h.1 ▸ h.2 ▸ hnalt)
        hadj, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    · have hnadj : ¬G.Adj (B.r (branchFinEquiv p₁ p_br (.inr ⟨a, b⟩)))
          (B.l (branchFinEquiv p₁ p_br (.inl j))) := by
        rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inl,
          attachBranches_adj_inr_inl, (B_br a).r_inj, B₁.l_inj]; exact h
      rw [qBipartiteLaplacian_apply_of_else G B q hne hnalt hnadj]
      rcases not_and_or.mp h with hb | hj <;> [dsimp only [j₀] at hb; skip] <;> simp [*]
  · intro a; ext b₁ b₂; simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact qBipartiteLaplacian_attachBranches_inr_inr_same B₁ B_br k₁ hp_br q hT₁ hT_br a b₁ b₂
  · intro a₁ a₂ hne; ext b₁ b₂; simp only [M, Matrix.submatrix_apply, Matrix.zero_apply]
    have hne' : branchFinEquiv p₁ p_br (.inr ⟨a₁, b₁⟩) ≠
        branchFinEquiv p₁ p_br (.inr ⟨a₂, b₂⟩) := fun h ↦
      hne (Sigma.mk.inj (Sum.inr.inj ((branchFinEquiv p₁ p_br).injective h))).1
    have hnalt : ¬IsAltPath G B.matching (B.r (branchFinEquiv p₁ p_br (.inr ⟨a₁, b₁⟩)))
        (B.l (branchFinEquiv p₁ p_br (.inr ⟨a₂, b₂⟩))) := by
      rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inr]
      exact not_attachBranches_isAltPath_inr_of_not_inBranch B₁ B_br k₁ hp_br a₁ b₁
        (by simpa [inBranch] using hne.symm)
    have hnadj : ¬G.Adj (B.r (branchFinEquiv p₁ p_br (.inr ⟨a₁, b₁⟩)))
        (B.l (branchFinEquiv p₁ p_br (.inr ⟨a₂, b₂⟩))) := by
      rw [attachBranchesBipartition_r_inr, attachBranchesBipartition_l_inr]
      exact attachBranches_not_adj_inr_inr_of_ne T₁ (B₁.l k₁) T_br _ hne _ _
    exact qBipartiteLaplacian_apply_of_else G B q hne' hnalt hnadj

end AttachBranchesMatrices


end AttachBranches

end Papers.arxiv_2309_10320
