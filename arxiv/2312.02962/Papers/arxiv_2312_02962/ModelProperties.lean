module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.Defs
import PaperLib.Combinatorics.Digraph.InTree

/-!
# Connectedness Characterization and Comparison with Recombination Networks

Formalization of Section *Properties of the perfect transfer model* of Alitzel López Sánchez and
Manuel Lafond, *Predicting Horizontal Gene Transfers with Perfect Transfer Networks*
(`arXiv:2312.02962v1`):

1. **Connectedness characterization**:
   `Papers.arxiv_2312_02962.explains_iff_connected`, characterizing when `l` explains
   `leafChars` on a tree-based network `G`.
2. **Comparison with ancestral recombination graphs**:
   - `IsDCrossover`, `BinaryCharLabeling`, `ExplainsWithDCrossovers`, `IsARG`, `IsARGInf`, and
     `charToBits`.
   - `ptn_diff_arg_d_nonempty`: explicit `11`-vertex, `5`-leaf tree-based network on `d + 2`
     characters in `PTN \ ARG_d` for every `d ≥ 1`.
   - `arg_one_diff_ptn_nonempty`: explicit `11`-vertex, `5`-leaf tree-based network on `2`
     characters in `ARG_1 \ PTN`.
   - `isARGInf_of_isPTN`: embedding of PTNs whose characters are not present at every leaf into
     `ARG_∞` (taking `d = max m 1`), with `exists_cherry_isPTN_and_not_isARGInf` showing
     necessity of the non-universal hypothesis.

All results are proved under standard Lean axioms.

## Formalization Notes

- In `arXiv:2312.02962v1` (`\label{prop:ptnvsarg}`, third bullet), `PTN(𝒮) ⊆ ARG_∞(𝒮)` omits the
  hypothesis that no character is present at every leaf (equivalently, absent at `ρ(G)`): if all
  leaves possess `c`, any PTN labeling has `c ∈ l(ρ(G))`, whereas `ExplainsWithDCrossovers`
  requires `f(ρ(G)) = 0…0` and at most one tree edge flipping `c` from `0` to `1`, failing on the
  `3`-vertex cherry (`exists_cherry_isPTN_and_not_isARGInf`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section ConnectednessCharacterization

private lemma exists_adj_of_reflTransGen_ne {α : Type*} {r : α → α → Prop} {a b : α}
    (hab : ReflTransGen r a b) (hne : a ≠ b) : ∃ z : α, r a z ∧ ReflTransGen r z b := by
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head _ z haz hzb _ => exact ⟨z, haz, hzb⟩

private lemma exists_adj_left_of_reflTransGen_ne {α : Type*} {r : α → α → Prop} {a b : α}
    (hab : ReflTransGen r a b) (hne : a ≠ b) : ∃ z : α, ReflTransGen r a z ∧ r z b := by
  induction hab with
  | refl => exact (hne rfl).elim
  | @tail z _ haz hzb _ => exact ⟨z, haz, hzb⟩

private lemma isSource_induce_of_forall_reflTransGen {V : Type*} {D : Digraph V}
    (hacyc : D.IsAcyclic) {S : Set V} {r : S}
    (hreach : ∀ u : S, ReflTransGen (D.induce S).Adj r u) : (D.induce S).IsSource r := by
  rw [Digraph.isSource_def]; intro u hadj
  exact Digraph.isAcyclic_iff.mp (hacyc.induce S) r (TransGen.tail'_iff.mpr ⟨u, hreach u, hadj⟩)

private lemma isWeaklyConnected_induce_of_reach {V : Type*} {D : Digraph V} {S : Set V}
    (r : S) (hreach : ∀ u : S, ReflTransGen (D.induce S).Adj r u) :
    isWeaklyConnected (D.induce S) := by
  rw [isWeaklyConnected_def]; let _ : Nonempty S := ⟨r⟩
  exact ⟨(Digraph.isQuasiStronglyConnected_iff.mpr ⟨r, hreach⟩).preconnected⟩

private lemma hasUniqueOrigin_iff_connected_and_unique_isSource {V : Type*} [Finite V]
    {D : Digraph V} (hacyc : D.IsAcyclic) (S : Set V) :
    HasUniqueOrigin D S ↔
      isWeaklyConnected (D.induce S) ∧ ∃! r : S, (D.induce S).IsSource r := by
  rw [hasUniqueOrigin_def]
  constructor
  · rintro ⟨r, ⟨hr, hreach⟩, _⟩
    have hreach' : ∀ u : S, ReflTransGen (D.induce S).Adj ⟨r, hr⟩ u := fun u ↦ hreach u.1 u.2
    exact ⟨isWeaklyConnected_induce_of_reach ⟨r, hr⟩ hreach',
      ⟨⟨r, hr⟩, isSource_induce_of_forall_reflTransGen hacyc hreach',
        fun s hs ↦ (Digraph.IsSource.eq_of_reflTransGen hs (hreach' s)).symm⟩⟩
  · rintro ⟨_, ⟨r₀, _, hr₀_uniq⟩⟩
    have hreach : ∀ u : S, ReflTransGen (D.induce S).Adj r₀ u := fun u ↦ by
      obtain ⟨s, hs_src, hsu⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen (hacyc.induce S) u
      rwa [hr₀_uniq s hs_src] at hsu
    exact ⟨r₀.1, ⟨r₀.2, fun u hu ↦ hreach ⟨u, hu⟩⟩, fun r' ⟨hr', hreach'⟩ ↦ congrArg Subtype.val
      (hr₀_uniq ⟨r', hr'⟩ (isSource_induce_of_forall_reflTransGen hacyc fun u ↦ hreach' u.1 u.2))⟩

private lemma isNoLoss_support_set_iff {V : Type*} [Fintype V]
    (G : TreeBasedNetwork V) (S : Set V) :
    (∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ S → v ∈ S) ↔
      S = Set.univ ∨
        (isWeaklyConnected (G.support.induce Sᶜ) ∧
          networkRoot G.isBinaryNetwork_digraph ∈ Sᶜ) := by
  let ρ := networkRoot G.isBinaryNetwork_digraph
  constructor
  · intro hclosed; by_cases huniv : S = Set.univ
    · exact Or.inl huniv
    · right; obtain ⟨u₀, hu₀⟩ := Set.nonempty_compl.mpr huniv
      have hρ : ρ ∈ Sᶜ := fun hρS ↦
        hu₀ ((G.reflTransGen_support_networkRoot u₀).recOn hρS fun {_ _} _ hxy ih ↦ hclosed hxy ih)
      have hreach : ∀ u : (Sᶜ : Set V), ReflTransGen (G.support.induce Sᶜ).Adj ⟨ρ, hρ⟩ u := by
        intro ⟨u, hu⟩; induction G.reflTransGen_support_networkRoot u with
        | refl => exact .refl
        | @tail x y _ hxy ih =>
          exact (ih fun hxS ↦ hu (hclosed hxy hxS)).tail ((Digraph.induce_adj).mpr hxy)
      exact ⟨isWeaklyConnected_induce_of_reach ⟨ρ, hρ⟩ hreach, hρ⟩
  · rintro (huniv | ⟨hconn, hρ⟩) u v huv hu
    · rw [huniv]; exact Set.mem_univ v
    · by_contra hv; let Dv : Set V := {x | ReflTransGen G.support.Adj v x}
      have hρ_notMem : ρ ∉ Dv := fun hρv ↦ G.networkRoot_isSource_support u
        ((Digraph.IsSource.eq_of_reflTransGen G.networkRoot_isSource_support hρv) ▸ huv)
      have hcut : ∀ {a b : V}, a ∈ Dv → b ∉ Dv →
          (G.support.Adj a b ∨ G.support.Adj b a) → a = v ∧ b = u := by
        intro a b ha hb hadj; rcases hadj with hab | hba
        · exact (hb (ha.tail hab)).elim
        · by_cases hav : a = v
          · subst hav; exact ⟨rfl, (Digraph.isRootedTree_iff.mp G.isRootedTree_support).2 a hba huv⟩
          · cases ha with
            | refl => exact (hav rfl).elim
            | @tail w _ hvw hwa =>
              exact (hb (((Digraph.isRootedTree_iff.mp G.isRootedTree_support).2 a hba hwa) ▸
                hvw)).elim
      rw [isWeaklyConnected_def] at hconn
      obtain ⟨p⟩ := hconn.preconnected ⟨ρ, hρ⟩ ⟨v, hv⟩
      have hstep : ∀ {x y : (Sᶜ : Set V)},
          (G.support.induce Sᶜ).toSimpleGraphInclusive.Walk x y →
          x.1 ∉ Dv → y.1 ∈ Dv → False := by
        intro x y p'; induction p' with
        | nil => intro hx hy; exact hx hy
        | @cons a b _ hadj _ ih =>
          intro ha hc; by_cases hb : b.1 ∈ Dv
          · rcases hadj.2 with hab | hba
            · exact a.2 ((hcut hb ha (.inr ((Digraph.induce_adj).mp hab))).2 ▸ hu)
            · exact a.2 ((hcut hb ha (.inl ((Digraph.induce_adj).mp hba))).2 ▸ hu)
          · exact ih hb hc
      exact hstep p hρ_notMem ReflTransGen.refl

/-- Theorem 1: a character labeling `l` explains `leafChars` on a
tree-based network `G` if and only if `l` matches `leafChars` on all leaves, each character
subgraph `G[V_c(l)]` is weakly connected with a unique source, and for each character `c` either
`V_c(l) = V` or `G.support[V̄_c(l)]` is weakly connected and contains the root `ρ(G)`. -/
theorem explains_iff_connected {V C : Type*} [Fintype V]
    (G : TreeBasedNetwork V) (leafChars : V → Finset C) (l : CharLabeling V C) :
    Explains G leafChars l ↔
      (∀ v ∈ networkLeaves G.digraph, l v = leafChars v) ∧
      (∀ c : C,
        isWeaklyConnected (G.digraph.induce (charVerts l c)) ∧
        ∃! r : charVerts l c, (G.digraph.induce (charVerts l c)).IsSource r) ∧
      (∀ c : C,
        charVerts l c = Set.univ ∨
        (isWeaklyConnected (G.support.induce (charComplVerts l c)) ∧
          networkRoot G.isBinaryNetwork_digraph ∈ charComplVerts l c)) := by
  rw [explains_def, isNoLoss_def]
  have horig_iff := forall_congr' fun c ↦ hasUniqueOrigin_iff_connected_and_unique_isSource
    G.isBinaryNetwork_digraph.isAcyclic (charVerts l c)
  have hnoloss_iff :
      (∀ ⦃u v : V⦄, G.support.Adj u v → l u ⊆ l v) ↔
        ∀ c : C, charVerts l c = Set.univ ∨
          (isWeaklyConnected (G.support.induce (charComplVerts l c)) ∧
            networkRoot G.isBinaryNetwork_digraph ∈ charComplVerts l c) := by
    have hswap : (∀ ⦃u v : V⦄, G.support.Adj u v → l u ⊆ l v) ↔
        ∀ c : C, ∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ charVerts l c → v ∈ charVerts l c := by
      simp only [Finset.subset_iff, mem_charVerts_iff]
      exact ⟨fun h c u v huv hc ↦ h huv hc, fun h u v huv c hc ↦ h c huv hc⟩
    rw [hswap]; refine forall_congr' fun c ↦ ?_; rw [charComplVerts_eq_compl]
    exact isNoLoss_support_set_iff G (charVerts l c)
  rw [horig_iff, hnoloss_iff]; tauto

end ConnectednessCharacterization

section RecombinationNetworks

/-- Segment index of position `j : Fin m` induced by cutpoints `cut : Fin d → Fin (m + 1)`. -/
def crossoverSegIdx {m d : ℕ} (cut : Fin d → Fin (m + 1)) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun k : Fin d ↦ (cut k).val ≤ j.val).card

private lemma crossoverSegIdx_mono {m d : ℕ} (cut : Fin d → Fin (m + 1)) :
    Monotone (crossoverSegIdx cut) := fun _ _ hj ↦ Finset.card_le_card fun k hk ↦ by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans hj

private lemma crossoverSegIdx_le {m d : ℕ} (cut : Fin d → Fin (m + 1)) (j : Fin m) :
    crossoverSegIdx cut j ≤ d := (Finset.card_filter_le _ _).trans (by simp)

/-- An `m`-bit string `B` is a `d`-crossover of `m`-bit strings `X` and `Y` if there exist
monotone cutpoints `cut : Fin d → Fin (m + 1)` and an initial parent choice `startWithY : Bool`
such that `B` alternates between `X` and `Y` across the `d + 1` induced segments. -/
def IsDCrossover (m d : ℕ) (B X Y : Fin m → Bool) : Prop :=
  ∃ (cut : Fin d → Fin (m + 1)) (startWithY : Bool),
    Monotone cut ∧
    ∀ j : Fin m,
      B j = if xor startWithY (decide (crossoverSegIdx cut j % 2 = 1)) then Y j else X j

/-- Definitional unfolding of `IsDCrossover`. -/
lemma isDCrossover_def (m d : ℕ) (B X Y : Fin m → Bool) :
    IsDCrossover m d B X Y =
      ∃ (cut : Fin d → Fin (m + 1)) (startWithY : Bool),
        Monotone cut ∧
        ∀ j : Fin m,
          B j = if xor startWithY (decide (crossoverSegIdx cut j % 2 = 1)) then Y j else X j := rfl

private def altRunCount {m : ℕ} (wantY : Fin m → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if h : j + 1 < m then
      altRunCount wantY j + if wantY ⟨j + 1, h⟩ = wantY ⟨j, Nat.lt_of_succ_lt h⟩ then 0 else 1
    else altRunCount wantY j

private lemma altRunCount_mono {m : ℕ} (wantY : Fin m → Bool) : Monotone (altRunCount wantY) := by
  intro a b hab; induction hab with
  | refl => exact le_rfl
  | step _ ih => dsimp [altRunCount]; split_ifs <;> omega

private lemma altRunCount_le {m : ℕ} (wantY : Fin m → Bool) (j : ℕ) : altRunCount wantY j ≤ j := by
  induction j with
  | zero => simp [altRunCount]
  | succ j ih => dsimp [altRunCount]; split_ifs <;> omega

private lemma altRunCount_parity {m : ℕ} (wantY : Fin m → Bool) (hm : 0 < m)
    {j : ℕ} (hj : j < m) :
    xor (wantY ⟨0, hm⟩) (decide (altRunCount wantY j % 2 = 1)) = wantY ⟨j, hj⟩ := by
  induction j with
  | zero => simp [altRunCount]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj; have hprev := ih hj'
    simp only [altRunCount, hj, ↓reduceDIte]
    by_cases heq : wantY ⟨j + 1, hj⟩ = wantY ⟨j, hj'⟩
    · simp [heq, hprev]
    · simp only [heq, ↓reduceIte]
      have hmod : (altRunCount wantY j + 1) % 2 = 1 ↔ altRunCount wantY j % 2 ≠ 1 := by omega
      cases h0 : wantY ⟨0, hm⟩ <;> cases h1 : wantY ⟨j, hj'⟩ <;> cases h2 : wantY ⟨j + 1, hj⟩
      all_goals simp_all

private lemma mem_iff_lt_card_of_downClosed {m : ℕ} (A : Finset (Fin m))
    (hdown : ∀ {x y : Fin m}, x ≤ y → y ∈ A → x ∈ A) (j : Fin m) :
    j ∈ A ↔ j.val < A.card := by
  constructor
  · intro hj
    have hcard := Finset.card_le_card (s := (Finset.range (j.val + 1)).attachFin
      fun n hn ↦ lt_of_lt_of_le (Finset.mem_range.mp hn) j.isLt) (t := A) fun x hx ↦ by
        simp only [Finset.mem_attachFin, Finset.mem_range] at hx
        exact hdown (Fin.le_def.mpr (Nat.le_of_lt_succ hx)) hj
    rw [Finset.card_attachFin, Finset.card_range] at hcard; omega
  · intro hlt; by_contra hj
    have hcard := Finset.card_le_card (s := A) (t := (Finset.range j.val).attachFin
      fun n hn ↦ lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.le_of_lt j.isLt)) fun x hx ↦ by
        simp only [Finset.mem_attachFin, Finset.mem_range]
        by_contra hge; push Not at hge; exact hj (hdown (Fin.le_def.mpr hge) hx)
    rw [Finset.card_attachFin, Finset.card_range] at hcard; omega

private lemma isDCrossover_max_of_forall_eq_or_eq {m : ℕ} {B X Y : Fin m → Bool}
    (h : ∀ j : Fin m, B j = X j ∨ B j = Y j) : IsDCrossover m (max m 1) B X Y := by
  by_cases hm : m = 0
  · subst hm; exact ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, false, fun _ _ _ ↦ le_rfl, fun j ↦ j.elim0⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let wantY : Fin m → Bool := fun j ↦ decide (B j ≠ X j)
    let d := max m 1
    let cut : Fin d → Fin (m + 1) := fun k ↦
      ⟨(Finset.univ.filter fun j : Fin m ↦ altRunCount wantY j.val ≤ k.val).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
    refine ⟨cut, wantY ⟨0, hm_pos⟩, fun k₁ k₂ hk ↦ by
      simp only [Fin.le_def, cut]
      exact Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hk,
      fun j ↦ ?_⟩
    have hseg : crossoverSegIdx cut j = altRunCount wantY j.val := by
      have hiff : ∀ k : Fin d, (cut k).val ≤ j.val ↔ k.val < altRunCount wantY j.val := by
        intro k; let A := Finset.univ.filter fun i : Fin m ↦ altRunCount wantY i.val ≤ k.val
        have hmem := mem_iff_lt_card_of_downClosed A (fun hxy hy ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact (altRunCount_mono wantY hxy).trans hy) j
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact not_lt.symm.trans ((not_congr hmem.symm).trans not_le)
      have hlt_d : altRunCount wantY j.val ≤ d :=
        (altRunCount_le wantY j.val).trans (le_trans (Nat.le_of_lt j.isLt) (le_max_left m 1))
      have hset : (Finset.univ.filter fun k : Fin d ↦ (cut k).val ≤ j.val) =
          (Finset.range (altRunCount wantY j.val)).attachFin
            (fun n hn ↦ lt_of_lt_of_le (Finset.mem_range.mp hn) hlt_d) := by ext k; simp [hiff k]
      rw [crossoverSegIdx, hset, Finset.card_attachFin, Finset.card_range]
    rw [hseg, altRunCount_parity wantY hm_pos j.isLt]
    rcases h j with hX | hY
    · simp [wantY, hX]
    · by_cases hXY : Y j = X j <;> simp [wantY, hY, hXY]

/-- A binary character labeling assigns an `m`-bit vector to each vertex. -/
abbrev BinaryCharLabeling (V : Type*) (m : ℕ) := V → Fin m → Bool

/-- A binary character labeling `f` explains `leafBits` with `d`-crossovers on `G` if `f` is
all-`false` at the root, agrees with `leafBits` on leaves, satisfies `IsDCrossover m d` at every
reticulation node, is monotone (`false → true` only) along every tree edge, and flips each
character `i : Fin m` from `false` to `true` on at most one tree edge. -/
def ExplainsWithDCrossovers {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) (d : ℕ)
    (f : BinaryCharLabeling V m) : Prop :=
  (f (networkRoot G.isBinaryNetwork_digraph) = fun _ ↦ false) ∧
  (∀ v ∈ networkLeaves G.digraph, f v = leafBits v) ∧
  (∀ v ∈ reticulationNodes G.digraph, ∀ u w : V,
    u ≠ w → G.digraph.Adj u v → G.digraph.Adj w v → IsDCrossover m d (f v) (f u) (f w)) ∧
  (∀ u v : V, IsTreeEdge G.digraph u v → ∀ i : Fin m, f u i = true → f v i = true) ∧
  (∀ i : Fin m, ∀ u₁ v₁ u₂ v₂ : V,
    IsTreeEdge G.digraph u₁ v₁ → f u₁ i = false → f v₁ i = true →
    IsTreeEdge G.digraph u₂ v₂ → f u₂ i = false → f v₂ i = true →
    u₁ = u₂ ∧ v₁ = v₂)

/-- Definitional unfolding of `ExplainsWithDCrossovers`. -/
lemma explainsWithDCrossovers_def {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) (d : ℕ)
    (f : BinaryCharLabeling V m) :
    ExplainsWithDCrossovers G leafBits d f =
      ((f (networkRoot G.isBinaryNetwork_digraph) = fun _ ↦ false) ∧
        (∀ v ∈ networkLeaves G.digraph, f v = leafBits v) ∧
        (∀ v ∈ reticulationNodes G.digraph, ∀ u w : V,
          u ≠ w → G.digraph.Adj u v → G.digraph.Adj w v → IsDCrossover m d (f v) (f u) (f w)) ∧
        (∀ u v : V, IsTreeEdge G.digraph u v → ∀ i : Fin m, f u i = true → f v i = true) ∧
        (∀ i : Fin m, ∀ u₁ v₁ u₂ v₂ : V,
          IsTreeEdge G.digraph u₁ v₁ → f u₁ i = false → f v₁ i = true →
          IsTreeEdge G.digraph u₂ v₂ → f u₂ i = false → f v₂ i = true →
          u₁ = u₂ ∧ v₁ = v₂)) := rfl

/-- `(G, leafBits)` is an ancestral recombination graph with `d`-crossovers (`ARG_d`). -/
def IsARG {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) (d : ℕ) : Prop :=
  ∃ f : BinaryCharLabeling V m, ExplainsWithDCrossovers G leafBits d f

/-- Definitional unfolding of `IsARG`. -/
lemma isARG_def {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) (d : ℕ) :
    IsARG G leafBits d = ∃ f : BinaryCharLabeling V m, ExplainsWithDCrossovers G leafBits d f := rfl

/-- `(G, leafBits)` is an ancestral recombination graph with unbounded crossovers (`ARG_∞`). -/
def IsARGInf {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ IsARG G leafBits d

/-- Definitional unfolding of `IsARGInf`. -/
lemma isARGInf_def {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafBits : V → Fin m → Bool) :
    IsARGInf G leafBits = ∃ d : ℕ, 1 ≤ d ∧ IsARG G leafBits d := rfl

/-- Indicator bit vector `β(S) : Fin m → Bool` of a character subset `S : Finset (Fin m)`. -/
def charToBits {m : ℕ} (S : Finset (Fin m)) : Fin m → Bool := fun i ↦ decide (i ∈ S)

/-- Definitional unfolding of `charToBits`. -/
lemma charToBits_def {m : ℕ} (S : Finset (Fin m)) : charToBits S = fun i ↦ decide (i ∈ S) := rfl

/-- Pointwise evaluation of `charToBits`. -/
@[simp, grind =]
theorem charToBits_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    charToBits S i = decide (i ∈ S) := rfl

end RecombinationNetworks

section SeparationWitnesses

private lemma mem_networkLeaves_fin_iff {n : ℕ} (hn : n ≠ 1) (D : Digraph (Fin n))
    [DecidableRel D.Adj] (v : Fin n) :
    v ∈ networkLeaves D ↔
      (Finset.univ.filter fun u ↦ D.Adj u v).card = 1 ∧
      (Finset.univ.filter fun w ↦ D.Adj v w).card = 0 := by
  rw [networkLeaves_def,
    ite_eq_right_iff.mpr (fun h ↦ by simp only [Fintype.card_fin] at h; exact absurd h hn)]
  simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]; exact Iff.rfl

private lemma mem_reticulationNodes_fin_iff {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] (v : Fin n) :
    v ∈ reticulationNodes D ↔
      (Finset.univ.filter fun u ↦ D.Adj u v).card = 2 ∧
      (Finset.univ.filter fun w ↦ D.Adj v w).card = 1 := by
  rw [reticulationNodes_def]
  simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]; exact Iff.rfl

private lemma isTreeEdge_fin_iff {n : ℕ} (hn : n ≠ 1) (D : Digraph (Fin n))
    [DecidableRel D.Adj] (u v : Fin n) :
    IsTreeEdge D u v ↔
      D.Adj u v ∧
      (((Finset.univ.filter fun x ↦ D.Adj x v).card = 1 ∧
          (Finset.univ.filter fun y ↦ D.Adj v y).card = 2) ∨
        ((Finset.univ.filter fun x ↦ D.Adj x v).card = 1 ∧
          (Finset.univ.filter fun y ↦ D.Adj v y).card = 0)) := by
  rw [isTreeEdge_def, treeNodes_def, mem_networkLeaves_fin_iff hn D v]
  simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]; exact Iff.rfl

private def sepParent : Fin 11 → Fin 11
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 4
  | 6 => 4 | 7 => 2 | 8 => 2 | 9 => 8 | 10 => 6

private def sepDepth : Fin 11 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3
  | 6 => 3 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 4

private def sepTopSort : Fin 11 ≃ Fin 11 where
  toFun
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
    | 7 => 6 | 8 => 7 | 9 => 8 | 6 => 9 | 10 => 10
  invFun
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
    | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 6 | 10 => 10
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def sepSupport : Digraph (Fin 11) where Adj u v := v ≠ 0 ∧ sepParent v = u
private def sepTransfer : Digraph (Fin 11) where Adj u v := u = 8 ∧ v = 6

private instance instDecidableRelSepSupport : DecidableRel sepSupport.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ≠ 0 ∧ sepParent v = u))
private instance instDecidableRelSepTransfer : DecidableRel sepTransfer.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 8 ∧ v = 6))
private instance instDecidableRelSepFull : DecidableRel (sepSupport ⊔ sepTransfer).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sepSupport.Adj u v ∨ sepTransfer.Adj u v))

private abbrev sepNetwork : TreeBasedNetwork (Fin 11) where
  support := sepSupport
  transfer := sepTransfer
  disjoint_edges := disjoint_iff.mpr (by ext u v; fin_cases u <;> fin_cases v <;> decide)
  isBinaryNetwork_digraph := by
    rw [isBinaryNetwork_def]
    simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    exact ⟨Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨sepTopSort,
      fun u v huv ↦ by fin_cases u <;> fin_cases v <;> revert huv <;> decide⟩,
      Or.inr ⟨⟨0, by decide, fun y hy ↦ by fin_cases y <;> revert hy <;> decide⟩,
        fun v ↦ by fin_cases v <;> decide⟩⟩
  no_subdivision_digraph := by
    rw [hasNoSubdivisionNodes_iff]
    simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    intro v; fin_cases v <;> decide
  isRootedTree_support :=
    Digraph.isRootedTree_reverse_of_parentMap sepSupport.reverse 0 sepParent sepDepth
      (fun _ _ ↦ Iff.rfl) (fun u hu ↦ by fin_cases u <;> simp_all [sepParent, sepDepth])
  leaves_eq := by
    ext v; rw [mem_networkLeaves_fin_iff (by decide), mem_networkLeaves_fin_iff (by decide)]
    fin_cases v <;> decide

private lemma sepNetwork_root_eq_zero : networkRoot sepNetwork.isBinaryNetwork_digraph = 0 :=
  (eq_networkRoot_of_inDegree_eq_zero sepNetwork.isBinaryNetwork_digraph
    (by rw [Digraph.inDegree_eq_card_filter]; decide)).symm

private lemma sep_hasUniqueOrigin_of_reach2 (S : Set (Fin 11)) (h2 : (2 : Fin 11) ∈ S)
    (hreach2 : ∀ u : S, ReflTransGen (sepNetwork.digraph.induce S).Adj ⟨2, h2⟩ u) :
    HasUniqueOrigin sepNetwork.digraph S := by
  have hacyc := sepNetwork.isBinaryNetwork_digraph.isAcyclic
  rw [hasUniqueOrigin_iff_connected_and_unique_isSource hacyc]
  exact ⟨isWeaklyConnected_induce_of_reach ⟨2, h2⟩ hreach2, ⟨2, h2⟩,
    isSource_induce_of_forall_reflTransGen hacyc hreach2,
    fun s hs ↦ (Digraph.IsSource.eq_of_reflTransGen hs (hreach2 s)).symm⟩

private def sepLeafCharsOne (d : ℕ) : Fin 11 → Finset (Fin (d + 2))
  | 7 | 9 => Finset.univ
  | 10 => Finset.univ.filter fun i : Fin (d + 2) ↦ i.val % 2 = 0
  | _ => ∅

private def sepLabelingOne (d : ℕ) : CharLabeling (Fin 11) (Fin (d + 2))
  | 2 | 7 | 8 | 9 => Finset.univ
  | 6 | 10 => Finset.univ.filter fun i : Fin (d + 2) ↦ i.val % 2 = 0
  | _ => ∅

/-- Proposition 2 (`\label{prop:ptnvsarg}`, part 1): for every `d ≥ 1`, there exist an `11`-vertex,
`5`-leaf tree-based network and leaf character sets on `d + 2` characters that form a PTN
(`IsPTN`) but not an `ARG_d` (`¬ IsARG ... d`). -/
theorem ptn_diff_arg_d_nonempty (d : ℕ) (_hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (G : TreeBasedNetwork V)
      (leafChars : V → Finset (Fin (d + 2))),
      IsPTN G leafChars ∧ ¬ IsARG G (fun v ↦ charToBits (leafChars v)) d := by
  refine ⟨Fin 11, inferInstance, sepNetwork, sepLeafCharsOne d, ?_, ?_⟩
  · rw [isPTN_def]; refine ⟨sepLabelingOne d, ?_⟩; rw [explains_def, isNoLoss_def]
    refine ⟨?_, ?_, ?_⟩
    · intro v hv; rw [mem_networkLeaves_fin_iff (by decide)] at hv
      fin_cases v; all_goals first | exact absurd hv (by decide) | rfl
    · intro u v huv
      fin_cases u <;> fin_cases v <;> revert huv <;> simp [sepSupport, sepParent, sepLabelingOne]
    · intro i
      have e27 : sepNetwork.digraph.Adj 2 7 := by decide
      have e28 : sepNetwork.digraph.Adj 2 8 := by decide
      have e89 : sepNetwork.digraph.Adj 8 9 := by decide
      have e86 : sepNetwork.digraph.Adj 8 6 := by decide
      have e610 : sepNetwork.digraph.Adj 6 10 := by decide
      by_cases hi : i.val % 2 = 0
      · have hverts : charVerts (sepLabelingOne d) i = {2, 6, 7, 8, 9, 10} := by
          ext v; fin_cases v <;> simp [charVerts_def, sepLabelingOne, hi]
        have h2 : (2 : Fin 11) ∈ charVerts (sepLabelingOne d) i := by simp [hverts]
        have h8 : (8 : Fin 11) ∈ charVerts (sepLabelingOne d) i := by simp [hverts]
        have h6 : (6 : Fin 11) ∈ charVerts (sepLabelingOne d) i := by simp [hverts]
        have r8 : ReflTransGen (sepNetwork.digraph.induce (charVerts (sepLabelingOne d) i)).Adj
            ⟨2, h2⟩ ⟨8, h8⟩ := .single ((Digraph.induce_adj).mpr e28)
        have r6 : ReflTransGen (sepNetwork.digraph.induce (charVerts (sepLabelingOne d) i)).Adj
            ⟨2, h2⟩ ⟨6, h6⟩ := r8.tail ((Digraph.induce_adj).mpr e86)
        refine sep_hasUniqueOrigin_of_reach2 _ h2 fun ⟨u, hu⟩ ↦ ?_
        have hu' : u ∈ ({2, 6, 7, 8, 9, 10} : Set (Fin 11)) := hverts ▸ hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl
        · exact r6
        · exact .single ((Digraph.induce_adj).mpr e27)
        · exact r8
        · exact r8.tail ((Digraph.induce_adj).mpr e89)
        · exact r6.tail ((Digraph.induce_adj).mpr e610)
      · have hverts : charVerts (sepLabelingOne d) i = {2, 7, 8, 9} := by
          ext v; fin_cases v <;> simp [charVerts_def, sepLabelingOne, hi]
        have h2 : (2 : Fin 11) ∈ charVerts (sepLabelingOne d) i := by simp [hverts]
        have h8 : (8 : Fin 11) ∈ charVerts (sepLabelingOne d) i := by simp [hverts]
        have r8 : ReflTransGen (sepNetwork.digraph.induce (charVerts (sepLabelingOne d) i)).Adj
            ⟨2, h2⟩ ⟨8, h8⟩ := .single ((Digraph.induce_adj).mpr e28)
        refine sep_hasUniqueOrigin_of_reach2 _ h2 fun ⟨u, hu⟩ ↦ ?_
        have hu' : u ∈ ({2, 7, 8, 9} : Set (Fin 11)) := hverts ▸ hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
        rcases hu' with rfl | rfl | rfl | rfl
        · exact .refl
        · exact .single ((Digraph.induce_adj).mpr e27)
        · exact r8
        · exact r8.tail ((Digraph.induce_adj).mpr e89)
  · rintro ⟨f, hf0, hfL, hfcross, hftree, hfuniq⟩
    rw [sepNetwork_root_eq_zero] at hf0
    have hleaf : ∀ v ∈ ({5, 7, 9, 10} : Finset (Fin 11)), v ∈ networkLeaves sepNetwork.digraph := by
      intro v hv; rw [mem_networkLeaves_fin_iff (by decide)]; fin_cases v <;> revert hv <;> decide
    have htree : ∀ p ∈ ({(0, 2), (4, 5), (2, 7), (2, 8), (8, 9), (6, 10)} :
        Finset (Fin 11 × Fin 11)), IsTreeEdge sepNetwork.digraph p.1 p.2 := by
      rintro ⟨u, v⟩ hp; rw [isTreeEdge_fin_iff (by decide)]
      fin_cases u <;> fin_cases v <;> revert hp <;> decide
    have hf4 : f 4 = fun _ ↦ false := funext fun i ↦ by
      have hf5i : f 5 i = false := by rw [hfL 5 (hleaf 5 (by decide))]; simp [sepLeafCharsOne]
      cases h4 : f 4 i with
      | false => rfl
      | true => rw [hftree 4 5 (htree (4, 5) (by decide)) i h4] at hf5i; cases hf5i
    have hf2 : ∀ i : Fin (d + 2), f 2 i = true := by
      intro i
      have hf7i : f 7 i = true := by rw [hfL 7 (hleaf 7 (by decide))]; simp [sepLeafCharsOne]
      have hf9i : f 9 i = true := by rw [hfL 9 (hleaf 9 (by decide))]; simp [sepLeafCharsOne]
      by_contra h2; have h2f : f 2 i = false := Bool.eq_false_iff.mpr h2
      cases h8 : f 8 i with
      | true => exact absurd (hfuniq i 2 7 2 8 (htree (2, 7) (by decide)) h2f hf7i
          (htree (2, 8) (by decide)) h2f h8).2 (by decide)
      | false => exact absurd (hfuniq i 2 7 8 9 (htree (2, 7) (by decide)) h2f hf7i
          (htree (8, 9) (by decide)) h8 hf9i).1 (by decide)
    have hf8 : f 8 = fun _ ↦ true := funext fun i ↦ hftree 2 8 (htree (2, 8) (by decide)) i (hf2 i)
    have hf6 : ∀ i : Fin (d + 2), f 6 i = decide (i.val % 2 = 0) := by
      intro i
      have hf10i : f 10 i = decide (i.val % 2 = 0) := by
        rw [hfL 10 (hleaf 10 (by decide))]; simp [sepLeafCharsOne]
      by_cases hi : i.val % 2 = 0
      · simp only [hi, decide_true] at hf10i ⊢
        cases h6 : f 6 i with
        | true => rfl
        | false => exact absurd (hfuniq i 0 2 6 10 (htree (0, 2) (by decide)) (congrFun hf0 i)
            (hf2 i) (htree (6, 10) (by decide)) h6 hf10i).1 (by decide)
      · simp only [hi, decide_false] at hf10i ⊢
        cases h6 : f 6 i with
        | false => rfl
        | true => rw [hftree 6 10 (htree (6, 10) (by decide)) i h6] at hf10i; cases hf10i
    have hret6 : (6 : Fin 11) ∈ reticulationNodes sepNetwork.digraph := by
      rw [mem_reticulationNodes_fin_iff]; decide
    obtain ⟨cut, startWithY, hmono, hB⟩ := hfcross 6 hret6 4 8 (by decide) (by decide) (by decide)
    have hstep : ∀ j : ℕ, (hj : j ≤ d + 1) → j ≤ crossoverSegIdx cut ⟨j, Nat.lt_succ_of_le hj⟩ := by
      intro j; induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj; have hprev := ih (Nat.le_of_succ_le hj)
        have hj0 : j < d + 2 := Nat.lt_of_succ_lt (Nat.lt_succ_of_le hj)
        have hj1 : j + 1 < d + 2 := Nat.lt_succ_of_le hj
        have hne_bit : f 6 ⟨j, hj0⟩ ≠ f 6 ⟨j + 1, hj1⟩ := by
          rw [hf6 ⟨j, hj0⟩, hf6 ⟨j + 1, hj1⟩]
          by_cases h1 : j % 2 = 0 <;> by_cases h2 : (j + 1) % 2 = 0 <;> simp [h1, h2] <;> omega
        have hseg_ne : crossoverSegIdx cut ⟨j, hj0⟩ ≠ crossoverSegIdx cut ⟨j + 1, hj1⟩ := by
          intro hseg_eq; apply hne_bit
          rw [hB ⟨j, hj0⟩, hB ⟨j + 1, hj1⟩, hseg_eq]; simp [hf4, hf8]
        have hseg_le : crossoverSegIdx cut ⟨j, hj0⟩ ≤ crossoverSegIdx cut ⟨j + 1, hj1⟩ :=
          crossoverSegIdx_mono cut (Fin.le_def.mpr (Nat.le_succ j))
        omega
    have hbig := hstep (d + 1) le_rfl
    have hbound := crossoverSegIdx_le cut ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
    omega

private def sepLeafCharsTwo : Fin 11 → Finset (Fin 2)
  | 3 | 5 => {0}
  | 7 | 9 => {1}
  | _ => ∅

private def sepArgLabelingTwo : BinaryCharLabeling (Fin 11) 2
  | 1 | 3 | 4 | 5 => ![true, false]
  | 2 | 7 | 8 | 9 => ![false, true]
  | _ => ![false, false]

private lemma sepArgLabelingTwo_flip_eq (i : Fin 2) (u v : Fin 11)
    (hte : IsTreeEdge sepNetwork.digraph u v)
    (hf : sepArgLabelingTwo u i = false) (ht : sepArgLabelingTwo v i = true) :
    (i = 0 ∧ u = 0 ∧ v = 1) ∨ (i = 1 ∧ u = 0 ∧ v = 2) := by
  rw [isTreeEdge_fin_iff (by decide)] at hte
  fin_cases i
  · left; refine ⟨rfl, ?_⟩; fin_cases u <;> fin_cases v <;> revert hte hf ht <;> decide
  · right; refine ⟨rfl, ?_⟩; fin_cases u <;> fin_cases v <;> revert hte hf ht <;> decide

/-- Proposition 2 (`\label{prop:ptnvsarg}`, part 2): there exist an `11`-vertex, `5`-leaf
tree-based network and leaf character sets on `2` characters in `ARG_1 \ PTN`. -/
theorem arg_one_diff_ptn_nonempty :
    ∃ (V : Type) (_ : Fintype V) (G : TreeBasedNetwork V)
      (leafChars : V → Finset (Fin 2)),
      IsARG G (fun v ↦ charToBits (leafChars v)) 1 ∧ ¬ IsPTN G leafChars := by
  refine ⟨Fin 11, inferInstance, sepNetwork, sepLeafCharsTwo, ?_, ?_⟩
  · rw [isARG_def]; refine ⟨sepArgLabelingTwo, ?_⟩; rw [explainsWithDCrossovers_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sepNetwork_root_eq_zero]; funext i; fin_cases i <;> rfl
    · intro v; rw [mem_networkLeaves_fin_iff (by decide)]
      fin_cases v <;> intro hv <;> revert hv <;> decide
    · intro v hv u w huw huv hwv
      rw [mem_reticulationNodes_fin_iff] at hv
      have hv6 : v = 6 := by fin_cases v <;> revert hv <;> decide
      subst hv6
      have huw_cases : (u = 4 ∧ w = 8) ∨ (u = 8 ∧ w = 4) := by
        fin_cases u <;> fin_cases w <;> revert huw huv hwv <;> decide
      rcases huw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ ↦ 1, true, fun _ _ _ ↦ le_rfl, fun j ↦ by fin_cases j <;> decide⟩
      · exact ⟨fun _ ↦ 1, false, fun _ _ _ ↦ le_rfl, fun j ↦ by fin_cases j <;> decide⟩
    · intro u v hte i htrue; rw [isTreeEdge_fin_iff (by decide)] at hte
      fin_cases u <;> fin_cases v <;> fin_cases i <;> revert hte htrue <;> decide
    · intro i u₁ v₁ u₂ v₂ hte1 hf1 ht1 hte2 hf2 ht2
      have h1 := sepArgLabelingTwo_flip_eq i u₁ v₁ hte1 hf1 ht1
      have h2 := sepArgLabelingTwo_flip_eq i u₂ v₂ hte2 hf2 ht2
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨h0, rfl, rfl⟩ | ⟨h1', rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · cases h1'
      · cases h0
      · exact ⟨rfl, rfl⟩
  · rintro ⟨l, hlL, hnoloss, horig⟩; rw [isNoLoss_def] at hnoloss
    have hleaf : ∀ v ∈ ({3, 5, 10} : Finset (Fin 11)), v ∈ networkLeaves sepNetwork.digraph := by
      intro v hv; rw [mem_networkLeaves_fin_iff (by decide)]; fin_cases v <;> revert hv <;> decide
    have h0_in_3 : (0 : Fin 2) ∈ l 3 := by rw [hlL 3 (hleaf 3 (by decide))]; decide
    have h0_in_5 : (0 : Fin 2) ∈ l 5 := by rw [hlL 5 (hleaf 5 (by decide))]; decide
    have h0_not_10 : (0 : Fin 2) ∉ l 10 := by rw [hlL 10 (hleaf 10 (by decide))]; decide
    have h0_not_4 : (0 : Fin 2) ∉ l 4 := fun h4 ↦ h0_not_10
      (hnoloss (by decide : sepSupport.Adj 6 10) (hnoloss (by decide : sepSupport.Adj 4 6) h4))
    obtain ⟨r, ⟨hr_mem, hr_reach⟩, _⟩ := horig 0
    have h5_src : (sepNetwork.digraph.induce (charVerts l 0)).IsSource ⟨5, h0_in_5⟩ := by
      rw [Digraph.isSource_def]; rintro ⟨u, hu⟩ hadj
      rw [Digraph.induce_adj] at hadj; dsimp only at hadj
      have hu4 : u = 4 := by fin_cases u <;> revert hadj <;> decide
      exact h0_not_4 (hu4 ▸ hu)
    have hr5 : ⟨r, hr_mem⟩ = (⟨5, h0_in_5⟩ : charVerts l 0) :=
      Digraph.IsSource.eq_of_reflTransGen h5_src (hr_reach 5 h0_in_5)
    have h53 : ReflTransGen (sepNetwork.digraph.induce (charVerts l 0)).Adj
        ⟨5, h0_in_5⟩ ⟨3, h0_in_3⟩ := hr5 ▸ hr_reach 3 h0_in_3
    obtain ⟨z, hab, _⟩ := exists_adj_of_reflTransGen_ne h53
      (fun h ↦ absurd (congrArg Subtype.val h) (by decide : (5 : Fin 11) ≠ 3))
    rw [Digraph.induce_adj] at hab; rcases z with ⟨z, _⟩
    change sepNetwork.digraph.Adj 5 z at hab; revert hab; fin_cases z <;> decide

end SeparationWitnesses

section PTNToARGInf

private lemma subsingleton_of_ncard_le_one {α : Type*} {s : Set α}
    (hfin : s.Finite) (h : s.ncard ≤ 1) : s.Subsingleton := by
  intro a ha b hb; by_contra hne
  have hle : ({a, b} : Set α).ncard ≤ s.ncard :=
    Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption) hfin
  rw [Set.ncard_pair hne] at hle; omega

private lemma exists_support_parent_of_ne_root {V : Type*} [Fintype V]
    (G : TreeBasedNetwork V) {v : V} (hv : v ≠ networkRoot G.isBinaryNetwork_digraph) :
    ∃ p : V, G.support.Adj p v := by
  induction G.reflTransGen_support_networkRoot v with
  | refl => exact (hv rfl).elim
  | @tail p _ _ hpv _ => exact ⟨p, hpv⟩

private lemma reticulation_not_mem_networkLeaves {V : Type*} [Fintype V]
    {G : TreeBasedNetwork V} {v : V} (hv : v ∈ reticulationNodes G.digraph) :
    v ∉ networkLeaves G.digraph := by
  rw [reticulationNodes_def, Set.mem_ofPred_eq] at hv; rw [networkLeaves_def]
  split_ifs with hcard
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    have h0 : G.digraph.inDegree v = 0 := Digraph.isSource_iff_inDegree_eq_zero.mp
      fun u hu ↦ G.isBinaryNetwork_digraph.1.isLoopless v (Subsingleton.elim u v ▸ hu)
    omega
  · simp [hv.1]

private lemma inDegree_eq_one_of_isTreeEdge {V : Type*} [Fintype V]
    {G : TreeBasedNetwork V} {u v : V} (hte : IsTreeEdge G.digraph u v) :
    G.digraph.inDegree v = 1 := by
  rw [isTreeEdge_def, treeNodes_def, networkLeaves_def] at hte
  rcases hte.2 with htree | hleaf
  · rw [Set.mem_ofPred_eq] at htree; exact htree.1
  · split_ifs at hleaf with hcard
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      exact (G.isBinaryNetwork_digraph.1.isLoopless v (Subsingleton.elim u v ▸ hte.1)).elim
    · rw [Set.mem_ofPred_eq] at hleaf; exact hleaf.1

private lemma isTreeEdge_support_adj {V : Type*} [Fintype V]
    {G : TreeBasedNetwork V} {u v : V} (hte : IsTreeEdge G.digraph u v) :
    G.support.Adj u v := by
  have hdeg1 := inDegree_eq_one_of_isTreeEdge hte; rw [isTreeEdge_def] at hte
  rcases hte.1 with hsup | htr
  · exact hsup
  · exfalso
    have hne_root : v ≠ networkRoot G.isBinaryNetwork_digraph := fun hvr ↦ by
      have h0 : G.digraph.inDegree (networkRoot G.isBinaryNetwork_digraph) = 0 :=
        inDegree_networkRoot G.isBinaryNetwork_digraph
      rw [hvr] at hdeg1; omega
    obtain ⟨p, hpv⟩ := exists_support_parent_of_ne_root G hne_root
    have hpu : p ≠ u := fun hpeq ↦ G.not_transfer_of_support (hpeq ▸ hpv) htr
    have hle : ({p, u} : Set V).ncard ≤ G.digraph.inDegree v := by
      rw [Digraph.inDegree_def]
      exact Set.ncard_le_ncard (by rintro x (rfl | rfl) <;>
        [exact G.support_le_digraph hpv; exact G.transfer_le_digraph htr]) (Set.toFinite _)
    rw [Set.ncard_pair hpu] at hle; omega

private lemma exists_unique_support_child_of_reticulation {V : Type*} [Fintype V]
    {G : TreeBasedNetwork V} {v : V} (hv : v ∈ reticulationNodes G.digraph) :
    ∃! w : V, G.digraph.Adj v w ∧ G.support.Adj v w := by
  have hv_not_leaf : v ∉ networkLeaves G.support := by
    rw [G.leaves_eq]; exact reticulation_not_mem_networkLeaves hv
  rw [reticulationNodes_def, Set.mem_ofPred_eq] at hv
  have hin_sup_le : G.support.inDegree v ≤ 1 := by
    rw [Digraph.inDegree_def]
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun ha hb ↦
      (Digraph.isRootedTree_iff.mp G.isRootedTree_support).2 v ha hb
  have hne_root : v ≠ networkRoot G.isBinaryNetwork_digraph := fun hvr ↦ by
    have h0 : G.digraph.inDegree (networkRoot G.isBinaryNetwork_digraph) = 0 :=
      inDegree_networkRoot G.isBinaryNetwork_digraph
    rw [hvr] at hv; omega
  obtain ⟨p, hpv⟩ := exists_support_parent_of_ne_root G hne_root
  have hin_sup_pos : 0 < G.support.inDegree v := Digraph.inDegree_pos_iff.mpr ⟨p, hpv⟩
  have hin_sup : G.support.inDegree v = 1 := by omega
  have hout_sup_pos : 0 < G.support.outDegree v := by
    by_contra h0; push Not at h0; apply hv_not_leaf; rw [networkLeaves_def]
    split_ifs with hcard
    · exact Set.mem_univ v
    · exact ⟨hin_sup, Nat.eq_zero_of_le_zero h0⟩
  obtain ⟨w, hvw_sup⟩ := Digraph.outDegree_pos_iff.mp hout_sup_pos
  have hvw_dig : G.digraph.Adj v w := G.support_le_digraph hvw_sup
  have hout_le : (G.digraph.outNeighborSet v).ncard ≤ 1 := by rw [← Digraph.outDegree_def]; omega
  refine ⟨w, ⟨hvw_dig, hvw_sup⟩, fun w' ⟨hvw'_dig, _⟩ ↦
    subsingleton_of_ncard_le_one (Set.toFinite _) hout_le hvw'_dig hvw_dig⟩

private lemma peel_reticulation_origin {V : Type*} [Fintype V]
    {G : TreeBasedNetwork V} (S : Set V)
    (hclosed : ∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ S → v ∈ S)
    (horig : HasUniqueOrigin G.digraph S)
    {r : V} (hrS : r ∈ S)
    (hr_src : (G.digraph.induce S).IsSource ⟨r, hrS⟩)
    (hr_ret : r ∈ reticulationNodes G.digraph) :
    let S' := S \ {r}
    S' ⊆ S ∧ S'.ncard < S.ncard ∧
    (∀ v ∈ networkLeaves G.digraph, v ∈ S' ↔ v ∈ S) ∧
    (∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ S' → v ∈ S') ∧
    HasUniqueOrigin G.digraph S' := by
  intro S'
  have hacyc := G.isBinaryNetwork_digraph.isAcyclic
  obtain ⟨w, ⟨hrw_dig, hrw_sup⟩, hw_uniq⟩ := exists_unique_support_child_of_reticulation hr_ret
  have hwr : w ≠ r := (hacyc.isLoopless.ne_of_adj hrw_dig).symm
  have hwS' : w ∈ S' := ⟨hclosed hrw_sup hrS, hwr⟩
  have hreach_S : ∀ u : S, ReflTransGen (G.digraph.induce S).Adj ⟨r, hrS⟩ u := by
    rw [hasUniqueOrigin_iff_connected_and_unique_isSource hacyc] at horig
    obtain ⟨_, r₀, _, hr₀_uniq⟩ := horig; intro u
    obtain ⟨s, hs_src, hsu⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen (hacyc.induce S) u
    rw [hr₀_uniq ⟨r, hrS⟩ hr_src, ← hr₀_uniq s hs_src]; exact hsu
  have hw_reach_S' : ∀ u : S', ReflTransGen (G.digraph.induce S').Adj ⟨w, hwS'⟩ u := by
    rintro ⟨u, huS, hur⟩
    obtain ⟨z, hrz, hzu⟩ := exists_adj_of_reflTransGen_ne (hreach_S ⟨u, huS⟩)
      (fun h ↦ hur (congrArg Subtype.val h).symm)
    have hrz_dig : G.digraph.Adj r z.1 := (Digraph.induce_adj).mp hrz
    have hzw : z.1 = w := hw_uniq z.1 ⟨hrz_dig, by
      rcases (G.digraph_adj r z.1).mp hrz_dig with hs | ht
      · exact hs
      · exfalso
        have hdeg : G.digraph.outDegree r = 1 := (reticulationNodes_def G.digraph ▸ hr_ret).2
        have hout_le : (G.digraph.outNeighborSet r).ncard ≤ 1 := by
          rw [← Digraph.outDegree_def]; omega
        have hzw' := subsingleton_of_ncard_le_one (Set.toFinite _) hout_le hrz_dig hrw_dig
        exact G.not_transfer_of_support (hzw' ▸ hrw_sup) ht⟩
    have hzu_val : ∀ {a b : S}, ReflTransGen (G.digraph.induce S).Adj a b →
        ∀ (ha : a.1 ≠ r) (hb : b.1 ≠ r),
        ReflTransGen (G.digraph.induce S').Adj ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
      intro a b hab; induction hab with
      | refl => intro _ _; exact .refl
      | @tail x y hax hxy ih =>
        intro ha hb
        have hx_ne : x.1 ≠ r := fun hxr ↦ ha (congrArg Subtype.val
          (Digraph.IsSource.eq_of_reflTransGen hr_src ((Subtype.ext hxr : x = ⟨r, hrS⟩) ▸ hax)))
        have hxy_dig : G.digraph.Adj x.1 y.1 := (Digraph.induce_adj).mp hxy
        exact (ih ha hx_ne).tail ((Digraph.induce_adj).mpr hxy_dig)
    exact (Subtype.ext hzw : (⟨z.1, z.2, hzw ▸ hwr⟩ : S') = ⟨w, hwS'⟩) ▸
      hzu_val hzu (hzw ▸ hwr) hur
  refine ⟨Set.sdiff_subset, Set.ncard_sdiff_singleton_lt_of_mem hrS (Set.toFinite S),
    fun v hv ↦ ⟨fun h ↦ h.1,
      fun h ↦ ⟨h, fun hvr ↦ reticulation_not_mem_networkLeaves (hvr ▸ hr_ret) hv⟩⟩,
    fun u v huv huS' ↦ ⟨hclosed huv huS'.1, fun hvr ↦
      hr_src ⟨u, huS'.1⟩ ((Digraph.induce_adj).mpr (G.support_le_digraph (hvr ▸ huv)))⟩, ?_⟩
  rw [hasUniqueOrigin_iff_connected_and_unique_isSource hacyc]
  exact ⟨isWeaklyConnected_induce_of_reach ⟨w, hwS'⟩ hw_reach_S',
    ⟨w, hwS'⟩, isSource_induce_of_forall_reflTransGen hacyc hw_reach_S',
    fun s hs ↦ (Digraph.IsSource.eq_of_reflTransGen hs (hw_reach_S' s)).symm⟩

private lemma exists_nonretic_origin_set {V : Type*} [Fintype V] {G : TreeBasedNetwork V} :
    ∀ (n : ℕ) (S : Set V), S.ncard = n →
      (∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ S → v ∈ S) →
      HasUniqueOrigin G.digraph S →
      ∃ S' : Set V,
        S' ⊆ S ∧ (∀ v ∈ networkLeaves G.digraph, v ∈ S' ↔ v ∈ S) ∧
        (∀ ⦃u v : V⦄, G.support.Adj u v → u ∈ S' → v ∈ S') ∧
        HasUniqueOrigin G.digraph S' ∧
        ∃ (r : V) (hr : r ∈ S'),
          (G.digraph.induce S').IsSource ⟨r, hr⟩ ∧ r ∉ reticulationNodes G.digraph := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hclosed horig
    have horig' := horig
    rw [hasUniqueOrigin_iff_connected_and_unique_isSource
      G.isBinaryNetwork_digraph.isAcyclic] at horig'
    obtain ⟨_, ⟨r, hrS⟩, hr_src, _⟩ := horig'
    by_cases hret : r ∈ reticulationNodes G.digraph
    · obtain ⟨hsub, hlt, hleaves, hclosed', horig''⟩ :=
        peel_reticulation_origin S hclosed horig hrS hr_src hret
      obtain ⟨S'', hsub', hleaves', hclosed'', horig''', r', hr', hr'_src, hr'_nret⟩ :=
        ih (S \ {r}).ncard (hcard ▸ hlt) (S \ {r}) rfl hclosed' horig''
      exact ⟨S'', hsub'.trans hsub, fun v hv ↦ (hleaves' v hv).trans (hleaves v hv),
        hclosed'', horig''', r', hr', hr'_src, hr'_nret⟩
    · exact ⟨S, Set.Subset.rfl, fun _ _ ↦ Iff.rfl, hclosed, horig, r, hrS, hr_src, hret⟩

/-- Proposition 2 (`\label{prop:ptnvsarg}`, part 3): if `(G, leafChars)` is a perfect transfer
network on `Fin m` characters such that no character is present at every leaf, then `(G, leafChars)`
admits an ancestral recombination graph explanation with at most `max m 1` crossovers (`ARG_∞`). -/
theorem isARGInf_of_isPTN {V : Type*} [Fintype V] {m : ℕ}
    (G : TreeBasedNetwork V) (leafChars : V → Finset (Fin m))
    (hnonuniv : ∀ c : Fin m, ∃ v ∈ networkLeaves G.digraph, c ∉ leafChars v)
    (hptn : IsPTN G leafChars) :
    IsARGInf G (fun v ↦ charToBits (leafChars v)) := by
  classical
  obtain ⟨l₀, hl₀⟩ := hptn
  have hl₀_conn := (explains_iff_connected G leafChars l₀).mp hl₀
  rw [explains_def, isNoLoss_def] at hl₀
  obtain ⟨hl₀_leaves, hl₀_noloss, hl₀_orig⟩ := hl₀
  choose S hsub hleaves hclosed horig r hr hr_src hr_nret using fun c ↦
    exists_nonretic_origin_set (charVerts l₀ c).ncard (charVerts l₀ c) rfl
      (fun u v huv hu ↦ hl₀_noloss huv hu) (hl₀_orig c)
  let f : BinaryCharLabeling V m := fun v c ↦ decide (v ∈ S c)
  rw [isARGInf_def]; refine ⟨max m 1, le_max_right m 1, ?_⟩
  rw [isARG_def]; refine ⟨f, ?_⟩
  rw [explainsWithDCrossovers_def]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext c; simp only [f, decide_eq_false_iff_not]; intro hρS
    obtain ⟨v, hv, hvc⟩ := hnonuniv c
    have hv_compl : v ∈ charComplVerts l₀ c := by
      rw [mem_charComplVerts_iff, hl₀_leaves v hv]; exact hvc
    rcases hl₀_conn.2.2 c with huniv | ⟨_, hρ_compl⟩
    · rw [charComplVerts_eq_compl, huniv] at hv_compl; exact hv_compl (Set.mem_univ v)
    · exact hρ_compl (hsub c hρS)
  · intro v hv; funext c; simp only [f, charToBits_apply, decide_eq_decide]
    rw [hleaves c v hv, mem_charVerts_iff, hl₀_leaves v hv]
  · intro v hv_ret u w huw huv hwv
    apply isDCrossover_max_of_forall_eq_or_eq; intro c
    have hv_deg : G.digraph.inDegree v = 2 := by
      rw [reticulationNodes_def, Set.mem_ofPred_eq] at hv_ret; exact hv_ret.1
    have hin_eq : G.digraph.inNeighborSet v = {u, w} := by
      symm; refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzw
        · exact huv
        · rw [Set.mem_singleton_iff.mp hzw]; exact hwv
      · rw [← Digraph.inDegree_def, hv_deg, Set.ncard_pair huw]
    by_cases hvS : v ∈ S c
    · simp only [f, hvS, decide_true]
      have hvr : v ≠ r c := fun hveq ↦ hr_nret c (hveq ▸ hv_ret)
      have horig_c := horig c
      rw [hasUniqueOrigin_iff_connected_and_unique_isSource
        G.isBinaryNetwork_digraph.isAcyclic] at horig_c
      obtain ⟨_, r₀, _, hr₀_uniq⟩ := horig_c
      obtain ⟨s, hs_src, hsv⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen
        (G.isBinaryNetwork_digraph.isAcyclic.induce (S c)) ⟨v, hvS⟩
      rw [hr₀_uniq s hs_src, ← hr₀_uniq ⟨r c, hr c⟩ (hr_src c)] at hsv
      obtain ⟨z, _, hzv⟩ := exists_adj_left_of_reflTransGen_ne hsv
        (fun h ↦ hvr (congrArg Subtype.val h).symm)
      have hz_mem : z.1 ∈ ({u, w} : Set V) := hin_eq ▸ (Digraph.induce_adj).mp hzv
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
      rcases hz_mem with hzu | hzw
      · exact Or.inl (by simp [hzu ▸ z.2])
      · exact Or.inr (by simp [hzw ▸ z.2])
    · simp only [f, hvS, decide_false]
      have hne_root : v ≠ networkRoot G.isBinaryNetwork_digraph := fun hvr ↦ by
        have h0 : G.digraph.inDegree (networkRoot G.isBinaryNetwork_digraph) = 0 :=
          inDegree_networkRoot G.isBinaryNetwork_digraph
        rw [hvr] at hv_deg; omega
      obtain ⟨p, hpv⟩ := exists_support_parent_of_ne_root G hne_root
      have hp_mem : p ∈ ({u, w} : Set V) := hin_eq ▸ G.support_le_digraph hpv
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem
      rcases hp_mem with hpu | hpw
      · left; have hu_not : u ∉ S c := fun huS ↦ hvS (hclosed c (hpu ▸ hpv) huS); simp [hu_not]
      · right; have hw_not : w ∉ S c := fun hwS ↦ hvS (hclosed c (hpw ▸ hpv) hwS); simp [hw_not]
  · intro u v hte c hfu; simp only [f, decide_eq_true_eq] at hfu ⊢
    exact hclosed c (isTreeEdge_support_adj hte) hfu
  · intro c u₁ v₁ u₂ v₂ hte1 hf1 ht1 hte2 hf2 ht2
    simp only [f, decide_eq_false_iff_not, decide_eq_true_eq] at hf1 ht1 hf2 ht2
    have hsrc_of_flip : ∀ {u v : V}, IsTreeEdge G.digraph u v →
        u ∉ S c → (hv : v ∈ S c) → (G.digraph.induce (S c)).IsSource ⟨v, hv⟩ := by
      intro u v hte hu hv; rw [Digraph.isSource_def]; rintro ⟨z, hzS⟩ hadj
      rw [Digraph.induce_adj] at hadj
      have hdeg1 := inDegree_eq_one_of_isTreeEdge hte
      have hsub_in : (G.digraph.inNeighborSet v).Subsingleton :=
        subsingleton_of_ncard_le_one (Set.toFinite _) (Digraph.inDegree_def G.digraph v ▸ by omega)
      exact hu (hsub_in hadj hte.1 ▸ hzS)
    have horig_c := horig c
    rw [hasUniqueOrigin_iff_connected_and_unique_isSource
      G.isBinaryNetwork_digraph.isAcyclic] at horig_c
    obtain ⟨_, r₀, _, hr₀_uniq⟩ := horig_c
    have hv_eq : v₁ = v₂ := congrArg Subtype.val
      ((hr₀_uniq ⟨v₁, ht1⟩ (hsrc_of_flip hte1 hf1 ht1)).trans
        (hr₀_uniq ⟨v₂, ht2⟩ (hsrc_of_flip hte2 hf2 ht2)).symm)
    subst hv_eq
    have hdeg1 := inDegree_eq_one_of_isTreeEdge hte1
    have hsub_in : (G.digraph.inNeighborSet v₁).Subsingleton :=
      subsingleton_of_ncard_le_one (Set.toFinite _) (Digraph.inDegree_def G.digraph v₁ ▸ by omega)
    exact ⟨hsub_in hte1.1 hte2.1, rfl⟩

private def cherrySupport : Digraph (Fin 3) where Adj u v := u = 0 ∧ (v = 1 ∨ v = 2)

private instance instDecidableRelCherrySupport : DecidableRel cherrySupport.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ (v = 1 ∨ v = 2)))
private instance instDecidableRelCherrySupportRev : DecidableRel cherrySupport.reverse.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cherrySupport.Adj v u))
private instance instDecidableRelCherryFull :
    DecidableRel (cherrySupport ⊔ (⊥ : Digraph (Fin 3))).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cherrySupport.Adj u v ∨ False))

private abbrev cherryNetwork : TreeBasedNetwork (Fin 3) where
  support := cherrySupport
  transfer := ⊥
  disjoint_edges := disjoint_bot_right
  isBinaryNetwork_digraph := by
    rw [isBinaryNetwork_def]
    simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    exact ⟨Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 3),
      fun u v huv ↦ by fin_cases u <;> fin_cases v <;> revert huv <;> decide⟩,
      Or.inr ⟨⟨0, by decide, fun y hy ↦ by fin_cases y <;> revert hy <;> decide⟩,
        fun v ↦ by fin_cases v <;> decide⟩⟩
  no_subdivision_digraph := by
    rw [hasNoSubdivisionNodes_iff]
    simp only [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    intro v; fin_cases v <;> decide
  isRootedTree_support :=
    Digraph.isRootedTree_reverse_of_parentMap cherrySupport.reverse 0
      (fun _ ↦ 0) (fun v ↦ if v = 0 then 0 else 1)
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)
      (fun u hu ↦ by fin_cases u <;> revert hu <;> decide)
  leaves_eq := by
    ext v; rw [mem_networkLeaves_fin_iff (by decide), mem_networkLeaves_fin_iff (by decide)]
    fin_cases v <;> decide

/-- Boundary witness for Proposition 2 (`\label{prop:ptnvsarg}`, part 3): on the `3`-vertex cherry
with root `0` and leaves `1, 2` both possessing character `0`, `(G, leafChars)` is a PTN (`IsPTN`)
but admits no ARG explanation (`¬ IsARGInf`), because any ARG labeling forces `f(0)[0] = false`
while both tree edges `(0, 1)` and `(0, 2)` must flip bit `0` to `true`. -/
theorem exists_cherry_isPTN_and_not_isARGInf :
    ∃ (V : Type) (_ : Fintype V) (G : TreeBasedNetwork V)
      (leafChars : V → Finset (Fin 1)),
      IsPTN G leafChars ∧ ¬ IsARGInf G (fun v ↦ charToBits (leafChars v)) := by
  let leafChars : Fin 3 → Finset (Fin 1) := fun v ↦ if v = 0 then ∅ else {0}
  refine ⟨Fin 3, inferInstance, cherryNetwork, leafChars, ?_, ?_⟩
  · rw [isPTN_def]; refine ⟨fun _ ↦ {0}, ?_⟩; rw [explains_def, isNoLoss_def]
    refine ⟨?_, fun _ _ _ ↦ Finset.Subset.rfl, fun c ↦ ?_⟩
    · intro v; rw [mem_networkLeaves_fin_iff (by decide)]
      fin_cases v <;> intro hv <;> revert hv <;> decide
    · fin_cases c
      have huniv : charVerts (fun _ : Fin 3 ↦ ({0} : Finset (Fin 1))) 0 = Set.univ := by
        ext v; simp [charVerts_def]
      change HasUniqueOrigin cherryNetwork.digraph
        (charVerts (fun _ : Fin 3 ↦ ({0} : Finset (Fin 1))) 0)
      rw [huniv, hasUniqueOrigin_def]
      refine ⟨0, ⟨Set.mem_univ 0, fun u _ ↦ ?_⟩, ?_⟩
      · fin_cases u
        · exact .refl
        · exact .single ((Digraph.induce_adj).mpr (by decide : cherryNetwork.digraph.Adj 0 1))
        · exact .single ((Digraph.induce_adj).mpr (by decide : cherryNetwork.digraph.Adj 0 2))
      · rintro r ⟨_, hr_reach⟩
        have hnot0 : ∀ r : Fin 3, r ≠ 0 →
            ¬ ReflTransGen (cherryNetwork.digraph.induce Set.univ).Adj
              ⟨r, Set.mem_univ r⟩ ⟨0, Set.mem_univ 0⟩ := by
          intro r hr hreach; cases hreach with
          | refl => exact hr rfl
          | @tail z _ _ hadj =>
            rw [Digraph.induce_adj] at hadj; rcases z with ⟨z, _⟩
            change cherryNetwork.digraph.Adj z 0 at hadj; revert hadj; fin_cases z <;> decide
        fin_cases r
        · rfl
        · exact (hnot0 1 (by decide) (hr_reach 0 (Set.mem_univ 0))).elim
        · exact (hnot0 2 (by decide) (hr_reach 0 (Set.mem_univ 0))).elim
  · rintro ⟨d, _, f, hf0, hfL, _, _, hfuniq⟩
    have hroot : networkRoot cherryNetwork.isBinaryNetwork_digraph = 0 :=
      (eq_networkRoot_of_inDegree_eq_zero cherryNetwork.isBinaryNetwork_digraph
        (by rw [Digraph.inDegree_eq_card_filter]; decide)).symm
    rw [hroot] at hf0
    have hl1 : (1 : Fin 3) ∈ networkLeaves cherryNetwork.digraph := by
      rw [mem_networkLeaves_fin_iff (by decide)]; decide
    have hl2 : (2 : Fin 3) ∈ networkLeaves cherryNetwork.digraph := by
      rw [mem_networkLeaves_fin_iff (by decide)]; decide
    have hte01 : IsTreeEdge cherryNetwork.digraph 0 1 := by
      rw [isTreeEdge_fin_iff (by decide)]; decide
    have hte02 : IsTreeEdge cherryNetwork.digraph 0 2 := by
      rw [isTreeEdge_fin_iff (by decide)]; decide
    have hf00 : f 0 0 = false := congrFun hf0 0
    have hf10 : f 1 0 = true := by rw [hfL 1 hl1]; decide
    have hf20 : f 2 0 = true := by rw [hfL 2 hl2]; decide
    exact absurd (hfuniq 0 0 1 0 2 hte01 hf00 hf10 hte02 hf00 hf20).2 (by decide)

end PTNToARGInf

end Papers.arxiv_2312_02962
