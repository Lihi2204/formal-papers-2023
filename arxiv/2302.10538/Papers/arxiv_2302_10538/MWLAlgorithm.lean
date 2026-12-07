module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# The $t$-Dimensional $\mathsf{mwl}$ Color Refinement Algorithm

Formalizes Definition 5.1 (`def:alg-mwl`) and stabilization (`mwlColor_stabilize`,
`mwlEquiv_iff_mwlEquivAt_bound`, `mwlEquiv_iff_mwlColorInf_multiset`) from Section 5
(`sec:polytime`) of `final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section MWLAlgorithm

lemma count_map_univ {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (b : β) :
    (Finset.univ.val.map f).count b = (Finset.univ.filter fun a ↦ f a = b).card := by
  classical
  rw [Multiset.count_map, ← Finset.card_val, ← Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Atomic equality and adjacency matrix of an `m`-tuple in a graph `G`. -/
@[expose] def relMatMWL {m : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : Fin m → V) : Matrix (Fin m) (Fin m) (Bool × Bool) :=
  Matrix.of fun i j ↦ (decide (v i = v j), decide (G.Adj (v i) (v j)))

lemma relMatMWL_eq_iff {m : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Fin m → V} {h : Fin m → W} : relMatMWL G g = relMatMWL H h ↔ SameRelType G H g h := by
  rw [sameRelType_iff]
  refine ⟨fun heq i j ↦ ?_, fun hs ↦ ?_⟩
  · simpa [relMatMWL] using congrArg (fun M : Matrix (Fin m) (Fin m) (Bool × Bool) ↦ M i j) heq
  · ext i j <;> simp [relMatMWL, (hs i j).1, (hs i j).2]

/-- Stratified `(t, t)`-pair color space after `r` iterations of $t$-dimensional $\mathsf{mwl}$. -/
@[expose] def MWLColor (t : ℕ) : ℕ → Type
  | 0 => Matrix (Fin (2 * t)) (Fin (2 * t)) (Bool × Bool)
  | r + 1 =>
    (Equiv.Perm (Fin (2 * t)) → MWLColor t r) ×
      Multiset ((Equiv.Perm (Fin (2 * t)) → MWLColor t r) ×
        (Equiv.Perm (Fin (2 * t)) → MWLColor t r))

/-- Half-round color space `MWLHalfColor t r` recording colors across $\mathfrak{S}_{2t}$. -/
abbrev MWLHalfColor (t r : ℕ) : Type :=
  Equiv.Perm (Fin (2 * t)) → MWLColor t r

/-- Decidable equality for stratified $\mathsf{mwl}$ colors `MWLColor t r`. -/
instance instDecidableEqMWLColor (t : ℕ) : (r : ℕ) → DecidableEq (MWLColor t r)
  | 0 => inferInstanceAs (DecidableEq (Matrix (Fin (2 * t)) (Fin (2 * t)) (Bool × Bool)))
  | r + 1 =>
    let _ : DecidableEq (MWLColor t r) := instDecidableEqMWLColor t r
    let _ : DecidableEq (MWLHalfColor t r) := fun f g ↦
      decidable_of_iff (∀ σ : Equiv.Perm (Fin (2 * t)), f σ = g σ) funext_iff.symm
    inferInstanceAs (DecidableEq (MWLHalfColor t r ×
      Multiset (MWLHalfColor t r × MWLHalfColor t r)))

/-- Left `t`-tuple obtained by permuting `concatTuple u v` by `σ`. -/
@[expose] def permLeft {α : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (u v : Fin t → α) : Fin t → α :=
  splitLeft (fun k ↦ concatTuple u v (σ k))

/-- Right `t`-tuple obtained by permuting `concatTuple u v` by `σ`. -/
@[expose] def permRight {α : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (u v : Fin t → α) : Fin t → α :=
  splitRight (fun k ↦ concatTuple u v (σ k))

lemma permLeft_apply {α : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (u v : Fin t → α) (i : Fin t) :
    permLeft σ u v i = concatTuple u v (σ (joinFin t (.inl i))) := rfl

lemma permRight_apply {α : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (u v : Fin t → α) (i : Fin t) :
    permRight σ u v i = concatTuple u v (σ (joinFin t (.inr i))) := rfl

@[simp]
lemma permLeft_one {α : Type*} {t : ℕ} (u v : Fin t → α) :
    permLeft (1 : Equiv.Perm (Fin (2 * t))) u v = u := by
  ext i; simp [permLeft, splitLeft_apply]

@[simp]
lemma permRight_one {α : Type*} {t : ℕ} (u v : Fin t → α) :
    permRight (1 : Equiv.Perm (Fin (2 * t))) u v = v := by
  ext i; simp [permRight, splitRight_apply]

@[simp]
lemma concatTuple_permLeft_permRight {α : Type*} {t : ℕ}
    (σ : Equiv.Perm (Fin (2 * t))) (u v : Fin t → α) (k : Fin (2 * t)) :
    concatTuple (permLeft σ u v) (permRight σ u v) k = concatTuple u v (σ k) := by
  change concatTuple (splitLeft fun m ↦ concatTuple u v (σ m))
    (splitRight fun m ↦ concatTuple u v (σ m)) k = _
  rw [concatTuple_split]

/-- Lift a pair-coloring `f` to its $\mathfrak{S}_{2t}$-half-color map. -/
@[expose] def mwlHalfOf {V : Type*} {t : ℕ} {C : Type} (f : (Fin t → V) → (Fin t → V) → C)
    (u v : Fin t → V) : Equiv.Perm (Fin (2 * t)) → C :=
  fun σ ↦ f (permLeft σ u v) (permRight σ u v)

/-- Color assigned to `(u, v) ∈ V^t × V^t` after `r` rounds of $t$-dimensional $\mathsf{mwl}$. -/
@[expose] def mwlColor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : (r : ℕ) → (Fin t → V) → (Fin t → V) → MWLColor t r
  | 0, u, v => relMatMWL G (concatTuple u v)
  | r + 1, u, v =>
    (mwlHalfOf (mwlColor G t r) u v,
      Finset.univ.val.map fun w : Fin t → V ↦
        (mwlHalfOf (mwlColor G t r) u w, mwlHalfOf (mwlColor G t r) w v))

/-- Half-round color
$\mathsf{mwl}_G^{r + 1/2}(u, v) = (\sigma \mapsto \mathsf{mwl}_G^r(\sigma(u v)))$. -/
@[expose] def mwlHalfColor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t r : ℕ) (u v : Fin t → V) : MWLHalfColor t r :=
  mwlHalfOf (mwlColor G t r) u v

@[simp]
lemma mwlColor_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (u v : Fin t → V) :
    mwlColor G t 0 u v = relMatMWL G (concatTuple u v) := rfl

@[simp]
lemma mwlColor_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t r : ℕ) (u v : Fin t → V) :
    mwlColor G t (r + 1) u v =
      (mwlHalfColor G t r u v,
        Finset.univ.val.map fun w : Fin t → V ↦
          (mwlHalfColor G t r u w, mwlHalfColor G t r w v)) := rfl

@[simp, grind =]
lemma mwlHalfColor_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t r : ℕ) (u v : Fin t → V) (σ : Equiv.Perm (Fin (2 * t))) :
    mwlHalfColor G t r u v σ = mwlColor G t r (permLeft σ u v) (permRight σ u v) := rfl

/-- Project a round-`(r + s)` $\mathsf{mwl}$ color back to round `r`. -/
@[expose] def mwlColorProj {t r : ℕ} : (s : ℕ) → MWLColor t (r + s) → MWLColor t r
  | 0, c => c
  | s + 1, c => mwlColorProj s (c.1 1)

@[simp]
lemma mwlColorProj_mwlColor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t r s : ℕ) (u v : Fin t → V) :
    mwlColorProj s (mwlColor G t (r + s) u v) = mwlColor G t r u v := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change mwlColorProj s ((mwlColor G t ((r + s) + 1) u v).1 1) = mwlColor G t r u v
    rw [mwlColor_succ]
    simpa [mwlHalfColor_apply] using ih

lemma mwlColor_eq_of_succ {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {t r : ℕ} {u₁ v₁ : Fin t → V} {u₂ v₂ : Fin t → W}
    (h : mwlColor G t (r + 1) u₁ v₁ = mwlColor H t (r + 1) u₂ v₂) :
    mwlColor G t r u₁ v₁ = mwlColor H t r u₂ v₂ := by
  have h1 := congrFun (congrArg Prod.fst h) 1
  simpa [mwlColor_succ, mwlHalfColor_apply] using h1

lemma mwlColor_eq_of_add {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {t r : ℕ} (s : ℕ) {u₁ v₁ : Fin t → V} {u₂ v₂ : Fin t → W}
    (h : mwlColor G t (r + s) u₁ v₁ = mwlColor H t (r + s) u₂ v₂) :
    mwlColor G t r u₁ v₁ = mwlColor H t r u₂ v₂ := by
  have hp := congrArg (mwlColorProj s) h
  simpa only [mwlColorProj_mwlColor] using hp

private lemma mwlColor_congr_round {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {t r₁ r₂ : ℕ} (hr : r₁ = r₂)
    {u v : Fin t → V} {x y : Fin t → W}
    (h : mwlColor G t r₁ u v = mwlColor H t r₁ x y) :
    mwlColor G t r₂ u v = mwlColor H t r₂ x y := by
  subst hr; exact h

private def sumMWLColor {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W) → MWLColor t r
  | .inl a => mwlColor G t r a.1 a.2
  | .inr b => mwlColor H t r b.1 b.2

private lemma sumMWLColor_congr_round {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {t r₁ r₂ : ℕ} (hr : r₁ = r₂) {p q}
    (h : sumMWLColor G H t r₁ p = sumMWLColor G H t r₁ q) :
    sumMWLColor G H t r₂ p = sumMWLColor G H t r₂ q := by
  subst hr; exact h

private def sumMWLHalfColor {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W) → MWLHalfColor t r
  | .inl a => mwlHalfColor G t r a.1 a.2
  | .inr b => mwlHalfColor H t r b.1 b.2

private def sumPerm {V W : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) :
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W) →
    (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W)
  | .inl a => .inl (permLeft σ a.1 a.2, permRight σ a.1 a.2)
  | .inr b => .inr (permLeft σ b.1 b.2, permRight σ b.1 b.2)

private lemma sumMWLHalfColor_apply {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ)
    (x : (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W))
    (σ : Equiv.Perm (Fin (2 * t))) :
    sumMWLHalfColor G H t r x σ = sumMWLColor G H t r (sumPerm σ x) := by
  cases x <;> rfl

private lemma mwlColor_pair_step_refine {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t r : ℕ)
    (hstab : ∀ p q, sumMWLColor G H t r p = sumMWLColor G H t r q →
      sumMWLColor G H t (r + 1) p = sumMWLColor G H t (r + 1) q) :
    ∀ s : ℕ, ∀ p q, sumMWLColor G H t r p = sumMWLColor G H t r q →
      sumMWLColor G H t (r + s) p = sumMWLColor G H t (r + s) q := by
  classical
  intro s
  induction s with
  | zero => exact fun _ _ hpq ↦ hpq
  | succ s ih =>
    intro p q hpq
    have hhalf_eq (x y) (hxy : sumMWLHalfColor G H t r x = sumMWLHalfColor G H t r y) :
        sumMWLHalfColor G H t (r + s) x = sumMWLHalfColor G H t (r + s) y := by
      funext σ
      rw [sumMWLHalfColor_apply, sumMWLHalfColor_apply]
      apply ih
      simpa only [sumMWLHalfColor_apply] using congrFun hxy σ
    let f (c : MWLHalfColor t r) : MWLHalfColor t (r + s) :=
      if hc : ∃ z, sumMWLHalfColor G H t r z = c then sumMWLHalfColor G H t (r + s) hc.choose
      else sumMWLHalfColor G H t (r + s) p
    have hf (z) : f (sumMWLHalfColor G H t r z) = sumMWLHalfColor G H t (r + s) z := by
      have hz : ∃ z', sumMWLHalfColor G H t r z' = sumMWLHalfColor G H t r z := ⟨z, rfl⟩
      simp only [f, hz, ↓reduceDIte]
      exact hhalf_eq hz.choose z hz.choose_spec
    have hpq1 : sumMWLColor G H t (r + 1) p = sumMWLColor G H t (r + 1) q := hstab p q hpq
    have hfst : sumMWLHalfColor G H t (r + s) p = sumMWLHalfColor G H t (r + s) q := by
      apply hhalf_eq
      rcases p with a | a <;> rcases q with b | b <;> exact congrArg Prod.fst hpq1
    have hbag := congrArg (Multiset.map
      fun pair : MWLHalfColor t r × MWLHalfColor t r ↦ (f pair.1, f pair.2))
      (congrArg Prod.snd hpq1)
    have hfG (x y) : f (mwlHalfColor G t r x y) = mwlHalfColor G t (r + s) x y :=
      hf (.inl (x, y))
    have hfH (x y) : f (mwlHalfColor H t r x y) = mwlHalfColor H t (r + s) x y :=
      hf (.inr (x, y))
    rcases p with a | a <;> rcases q with b | b
    · simp only [sumMWLColor, mwlColor_succ, Multiset.map_map, Function.comp_def, hfG] at hbag
      exact Prod.ext hfst hbag
    · simp only [sumMWLColor, mwlColor_succ, Multiset.map_map, Function.comp_def,
        hfG, hfH] at hbag
      exact Prod.ext hfst hbag
    · simp only [sumMWLColor, mwlColor_succ, Multiset.map_map, Function.comp_def,
        hfG, hfH] at hbag
      exact Prod.ext hfst hbag
    · simp only [sumMWLColor, mwlColor_succ, Multiset.map_map, Function.comp_def, hfH] at hbag
      exact Prod.ext hfst hbag

private lemma mwlColor_pair_stabilize_aux {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℕ) {r : ℕ}
    (hr : (Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t) - 1 ≤ r) :
    ∀ s : ℕ, ∀ p q, sumMWLColor G H t r p = sumMWLColor G H t r q →
      sumMWLColor G H t (r + s) p = sumMWLColor G H t (r + s) q := by
  classical
  let α := (Fin t → V) × (Fin t → V) ⊕ (Fin t → W) × (Fin t → W)
  let fstC (i : ℕ) (c : MWLColor t (i + 1)) : MWLColor t i := c.1 1
  have hfst (i : ℕ) (z : α) : fstC i (sumMWLColor G H t (i + 1) z) = sumMWLColor G H t i z := by
    cases z <;> simp [sumMWLColor, fstC, mwlColor_succ, mwlHalfColor_apply]
  let numC (i : ℕ) : ℕ := (Finset.univ.image (sumMWLColor G H t i)).card
  have himg (i : ℕ) : (Finset.univ.image (sumMWLColor G H t (i + 1))).image (fstC i) =
      Finset.univ.image (sumMWLColor G H t i) := by
    ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨z, rfl⟩, hc⟩ ↦ ⟨z, hc ▸ (hfst i z).symm⟩,
      fun ⟨z, hz⟩ ↦ ⟨_, ⟨z, rfl⟩, (hfst i z).trans hz⟩⟩
  have hle (i : ℕ) : numC i ≤ numC (i + 1) := by
    change (Finset.univ.image (sumMWLColor G H t i)).card ≤ _
    rw [← himg i]; exact Finset.card_image_le
  let B := (Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)
  have hcard_α : Fintype.card α = B := by
    simp [α, B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]
  have hex : ∃ i ≤ B - 1, numC i = numC (i + 1) := by
    by_cases h0 : IsEmpty α
    · exact ⟨0, Nat.zero_le _, by simp [numC, Finset.univ_eq_empty]⟩
    · obtain ⟨u₀⟩ := not_isEmpty_iff.mp h0
      have hpos : 0 < numC 0 :=
        Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u₀)⟩
      have hBpos : 0 < B := hcard_α ▸ Fintype.card_pos_iff.mpr ⟨u₀⟩
      by_contra! hne
      have hinc : ∀ j ≤ B, numC 0 + j ≤ numC j := fun j hj ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have hjle : j ≤ B - 1 := by omega
          have := Nat.lt_of_le_of_ne (hle j) (hne j hjle)
          have := ih (Nat.le_of_succ_le hj)
          omega
      have h1 := hinc B le_rfl
      have hbd : numC B ≤ B :=
        (Finset.card_image_le (f := sumMWLColor G H t B)).trans
          (by rw [Finset.card_univ, hcard_α])
      omega
  rcases hex with ⟨i, hi_le, hi_eq⟩
  have hstab_i : ∀ p q : α,
      sumMWLColor G H t i p = sumMWLColor G H t i q →
      sumMWLColor G H t (i + 1) p = sumMWLColor G H t (i + 1) q :=
    fun p q hpq ↦ Finset.injOn_of_card_image_eq (f := fstC i)
      (s := Finset.univ.image (sumMWLColor G H t (i + 1))) (by rw [himg i]; exact hi_eq)
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      (Finset.mem_image_of_mem _ (Finset.mem_univ q)) (by rw [hfst, hfst]; exact hpq)
  intro s p q hpq
  have hpqi : sumMWLColor G H t i p = sumMWLColor G H t i q := by
    have hpqr := sumMWLColor_congr_round (Nat.add_sub_cancel' (hi_le.trans hr)).symm hpq
    have hproj (z : α) : sumMWLColor G H t i z = mwlColorProj (r - i)
        (sumMWLColor G H t (i + (r - i)) z) := by
      cases z <;> simp [sumMWLColor]
    rw [hproj p, hproj q, hpqr]
  have hres := mwlColor_pair_step_refine G H t i hstab_i (r - i + s) p q hpqi
  exact sumMWLColor_congr_round (by omega) hres

/-- $t$-dimensional $\mathsf{mwl}$ stabilizes within `(Fintype.card V) ^ (2 * t) - 1`
iterations. -/
theorem mwlColor_stabilize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) {r : ℕ} (hr : (Fintype.card V) ^ (2 * t) - 1 ≤ r) :
    ∀ s : ℕ, ∀ u₁ v₁ u₂ v₂ : Fin t → V,
      mwlColor G t r u₁ v₁ = mwlColor G t r u₂ v₂ →
      mwlColor G t (r + s) u₁ v₁ = mwlColor G t (r + s) u₂ v₂ := by
  intro s u₁ v₁ u₂ v₂ huv
  by_cases ht0 : t = 0
  · subst ht0
    have hu : u₁ = u₂ := Subsingleton.elim _ _
    have hv : v₁ = v₂ := Subsingleton.elim _ _
    subst hu; subst hv; rfl
  · have hr2 : (Fintype.card V) ^ (2 * t) + (Fintype.card Empty) ^ (2 * t) - 1 ≤ r := by
      simpa [ht0] using hr
    exact mwlColor_pair_stabilize_aux G (⊥ : SimpleGraph Empty) t hr2 s
      (.inl (u₁, v₁)) (.inl (u₂, v₂)) huv

/-- Stabilized $\mathsf{mwl}$ color sequence `r ↦ mwlColor G t r u v` representing
$\mathsf{mwl}_G^\infty(u, v)$. -/
@[expose] def mwlColorInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (u v : Fin t → V) : (r : ℕ) → MWLColor t r :=
  fun r ↦ mwlColor G t r u v

@[simp]
lemma mwlColorInf_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (u v : Fin t → V) (r : ℕ) :
    mwlColorInf G t u v r = mwlColor G t r u v := rfl

lemma mwlColorInf_eq_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {t : ℕ} {u v : Fin t → V} {x y : Fin t → W} :
    mwlColorInf G t u v = mwlColorInf H t x y ↔ ∀ r : ℕ, mwlColor G t r u v = mwlColor H t r x y :=
  funext_iff

/-- Stabilized $\mathsf{mwl}$ color equality reduces to round `|V|^{2t} + |W|^{2t}`. -/
theorem mwlColorInf_eq_iff_bound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (t : ℕ) {u v : Fin t → V} {x y : Fin t → W} :
    mwlColorInf G t u v = mwlColorInf H t x y ↔
      mwlColor G t ((Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)) u v =
        mwlColor H t ((Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)) x y := by
  rw [mwlColorInf_eq_iff]
  refine ⟨fun h ↦ h _, fun h r ↦ ?_⟩
  let R := (Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)
  change mwlColor G t R u v = mwlColor H t R x y at h
  by_cases hr : r ≤ R
  · exact mwlColor_eq_of_add (R - r) (mwlColor_congr_round (Nat.add_sub_cancel' hr).symm h)
  · have hle : R ≤ r := Nat.le_of_not_ge hr
    have hres := mwlColor_pair_stabilize_aux G H t (Nat.sub_le R 1) (r - R)
      (.inl (u, v)) (.inr (x, y)) h
    exact mwlColor_congr_round (Nat.add_sub_cancel' hle) hres

/-- Round-`r` $t$-dimensional $\mathsf{mwl}$ equivalence between finite graphs `G` and `H`. -/
@[expose] def MWLEquivAt (t r : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColor G t r p.1 p.2) =
    Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t r q.1 q.2

lemma mwlEquivAt_def (t r : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    MWLEquivAt t r G H =
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V
       let _ : DecidableEq W := Classical.decEq W
       let _ := Classical.decRel G.Adj
       let _ := Classical.decRel H.Adj
       (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColor G t r p.1 p.2) =
         Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦
           mwlColor H t r q.1 q.2) := rfl

/-- Indistinguishability by the $t$-dimensional $\mathsf{mwl}$ algorithm (`def:alg-mwl`). -/
@[expose] def MWLEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ r : ℕ, MWLEquivAt t r G H

lemma mwlEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    MWLEquiv t G H = ∀ r : ℕ, MWLEquivAt t r G H := rfl

lemma MWLEquiv.card_eq {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : MWLEquiv t G H) :
    Fintype.card V = Fintype.card W := by
  have h0 := h 0
  rw [mwlEquivAt_def] at h0
  dsimp only at h0
  have hcard := congrArg Multiset.card h0
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin] at hcard
  have hmul : Fintype.card V ^ (2 * t) = Fintype.card W ^ (2 * t) := by
    rw [two_mul, pow_add, pow_add]; convert hcard
  exact Nat.pow_left_injective (by omega : 2 * t ≠ 0) hmul

lemma MWLEquiv.nonempty_iff {t : ℕ} (ht : 1 ≤ t) {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : MWLEquiv t G H) :
    Nonempty V ↔ Nonempty W := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  simp only [← Fintype.card_pos_iff, h.card_eq ht]

lemma exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ π : α ≃ β, ∀ a : α, f a = g (π a) := by
  classical
  have hfib (c : γ) : (Finset.univ.filter fun a : α ↦ f a = c).card =
      (Finset.univ.filter fun b : β ↦ g b = c).card := by
    rw [← count_map_univ f c, ← count_map_univ g c, h]
  have he (c : γ) : Nonempty ({a : α // f a = c} ≃ {b : β // g b = c}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_subtype] using hfib c
  let e1 : α ≃ Σ c : γ, {a : α // f a = c} :=
    { toFun := fun a ↦ ⟨f a, a, rfl⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, a, ha⟩ ↦ by cases ha; rfl }
  let e2 : β ≃ Σ c : γ, {b : β // g b = c} :=
    { toFun := fun b ↦ ⟨g b, b, rfl⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, b, hb⟩ ↦ by cases hb; rfl }
  refine ⟨e1.trans ((Equiv.sigmaCongrRight fun c ↦ (he c).some).trans e2.symm), fun a ↦ ?_⟩
  exact ((he (f a)).some ⟨a, rfl⟩).2.symm

private lemma multiset_map_congr_round {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {t r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (h : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColor G t r₁ p.1 p.2) =
      Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t r₁ q.1 q.2) :
    (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColor G t r₂ p.1 p.2) =
      Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t r₂ q.1 q.2 := by
  subst hr; exact h

/-- `MWLEquiv` stabilizes at `r = (Fintype.card V) ^ (2 * t)` iterations. -/
theorem mwlEquiv_iff_mwlEquivAt_bound (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    MWLEquiv t G H ↔
      let _ : Fintype V := Fintype.ofFinite V
      MWLEquivAt t ((Fintype.card V) ^ (2 * t)) G H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  refine ⟨fun h ↦ h _, fun hB ↦ ?_⟩
  let B := (Fintype.card V) ^ (2 * t)
  rw [mwlEquivAt_def] at hB
  dsimp only at hB
  have hB' : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColor G t B p.1 p.2) =
      Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t B q.1 q.2 := by
    convert hB
  have hcard : (Fintype.card V) ^ (2 * t) = (Fintype.card W) ^ (2 * t) := by
    have hc := congrArg Multiset.card hB'
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ← pow_add] at hc
    simpa [two_mul] using hc
  by_cases hB0 : B = 0
  · have hVcard : Fintype.card ((Fin t → V) × (Fin t → V)) = 0 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, ← two_mul]
      exact hB0
    have hWcard : Fintype.card ((Fin t → W) × (Fin t → W)) = 0 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, ← two_mul]
      exact hcard.symm.trans hB0
    have hV0 := Fintype.card_eq_zero_iff.mp hVcard
    have hW0 := Fintype.card_eq_zero_iff.mp hWcard
    intro r
    rw [mwlEquivAt_def]
    dsimp only
    simp [Finset.univ_eq_empty]
  · have hBpos : 1 ≤ B := Nat.pos_of_ne_zero hB0
    have hVstab : ∀ p₁ p₂ : (Fin t → V) × (Fin t → V),
        mwlColor G t (B - 1) p₁.1 p₁.2 = mwlColor G t (B - 1) p₂.1 p₂.2 →
        mwlColor G t B p₁.1 p₁.2 = mwlColor G t B p₂.1 p₂.2 := fun p₁ p₂ hp ↦
      mwlColor_congr_round (Nat.sub_add_cancel hBpos)
        (mwlColor_stabilize G t (le_rfl : B - 1 ≤ B - 1) 1 p₁.1 p₁.2 p₂.1 p₂.2 hp)
    have hWstab : ∀ q₁ q₂ : (Fin t → W) × (Fin t → W),
        mwlColor H t (B - 1) q₁.1 q₁.2 = mwlColor H t (B - 1) q₂.1 q₂.2 →
        mwlColor H t B q₁.1 q₁.2 = mwlColor H t B q₂.1 q₂.2 := fun q₁ q₂ hq ↦ by
      have hB'le : (Fintype.card W) ^ (2 * t) - 1 ≤ B - 1 := by omega
      exact mwlColor_congr_round (Nat.sub_add_cancel hBpos)
        (mwlColor_stabilize H t hB'le 1 q₁.1 q₁.2 q₂.1 q₂.2 hq)
    have hpair_stab : ∀ p q,
        sumMWLColor G H t (B - 1) p = sumMWLColor G H t (B - 1) q →
        sumMWLColor G H t B p = sumMWLColor G H t B q := by
      have hcross (a : (Fin t → V) × (Fin t → V)) (b : (Fin t → W) × (Fin t → W))
          (hab : mwlColor G t (B - 1) a.1 a.2 = mwlColor H t (B - 1) b.1 b.2) :
          mwlColor G t B a.1 a.2 = mwlColor H t B b.1 b.2 := by
        have hmem : mwlColor G t B a.1 a.2 ∈
            Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t B q.1 q.2 :=
          hB' ▸ Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ a))
        rcases Multiset.mem_map.mp hmem with ⟨b', -, hb'⟩
        have hb'_prev : mwlColor H t (B - 1) b'.1 b'.2 = mwlColor H t (B - 1) b.1 b.2 := by
          have hb'1 := mwlColor_congr_round (Nat.sub_add_cancel hBpos).symm hb'
          exact (mwlColor_eq_of_succ hb'1).trans hab
        exact hb'.symm.trans (hWstab b' b hb'_prev)
      intro p q hpq
      rcases p with a | a <;> rcases q with b | b
      · exact hVstab a b hpq
      · exact hcross a b hpq
      · exact (hcross b a hpq.symm).symm
      · exact hWstab a b hpq
    intro r
    rw [mwlEquivAt_def]
    dsimp only
    by_cases hr : r ≤ B
    · have hB'' := multiset_map_congr_round (Nat.add_sub_cancel' hr).symm hB'
      have hmap := congrArg (Multiset.map (mwlColorProj (B - r))) hB''
      simp only [Multiset.map_map, Function.comp_def, mwlColorProj_mwlColor] at hmap
      convert hmap
    · have hBr : B ≤ r := Nat.le_of_not_ge hr
      obtain ⟨π, hπ⟩ := exists_equiv_of_map_univ_eq _ _ hB'
      have hπr (p : (Fin t → V) × (Fin t → V)) :
          mwlColor G t r p.1 p.2 = mwlColor H t r (π p).1 (π p).2 := by
        have hp_prev : mwlColor G t (B - 1) p.1 p.2 = mwlColor H t (B - 1) (π p).1 (π p).2 :=
          mwlColor_eq_of_succ (mwlColor_congr_round (Nat.sub_add_cancel hBpos).symm (hπ p))
        have hstep := mwlColor_pair_step_refine G H t (B - 1)
          (fun x y hxy ↦ sumMWLColor_congr_round (Nat.sub_add_cancel hBpos).symm
            (hpair_stab x y hxy))
          (r - (B - 1)) (.inl p) (.inr (π p)) hp_prev
        exact mwlColor_congr_round (by omega) hstep
      have hVmap : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
          mwlColor G t r p.1 p.2) =
          Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
            mwlColor H t r (π p).1 (π p).2 := by
        congr 1; funext p; exact hπr p
      have hmap_eq : (Finset.univ : Finset ((Fin t → V) × (Fin t → V))).val.map π =
          (Finset.univ : Finset ((Fin t → W) × (Fin t → W))).val := by
        simp
      have hfin : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
          mwlColor G t r p.1 p.2) =
          Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColor H t r q.1 q.2 := by
        rw [hVmap, ← hmap_eq, Multiset.map_map]
        rfl
      convert hfin

/-- Global $\mathsf{mwl}$ equivalence as multiset equality of stabilized colors. -/
theorem mwlEquiv_iff_mwlColorInf_multiset (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    MWLEquiv t G H ↔
      let _ : Fintype V := Fintype.ofFinite V
      let _ : Fintype W := Fintype.ofFinite W
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableEq W := Classical.decEq W
      let _ := Classical.decRel G.Adj
      let _ := Classical.decRel H.Adj
      (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColorInf G t p.1 p.2) =
        Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColorInf H t q.1 q.2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  constructor
  · intro h
    have hR := h ((Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t))
    rw [mwlEquivAt_def] at hR; dsimp only at hR
    have hR' : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
        mwlColor G t ((Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)) p.1 p.2) =
        Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦
          mwlColor H t ((Fintype.card V) ^ (2 * t) + (Fintype.card W) ^ (2 * t)) q.1 q.2 := by
      convert hR
    obtain ⟨π, hπ⟩ := exists_equiv_of_map_univ_eq _ _ hR'
    have hπ_inf (p : (Fin t → V) × (Fin t → V)) :
        mwlColorInf G t p.1 p.2 = mwlColorInf H t (π p).1 (π p).2 :=
      (mwlColorInf_eq_iff_bound t).mpr (hπ p)
    have hVmap : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
        mwlColorInf G t p.1 p.2) =
        Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
          mwlColorInf H t (π p).1 (π p).2 := by
      congr 1; funext p; exact hπ_inf p
    have hmap_eq : (Finset.univ : Finset ((Fin t → V) × (Fin t → V))).val.map π =
        (Finset.univ : Finset ((Fin t → W) × (Fin t → W))).val := by
      simp
    have hfin : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦
        mwlColorInf G t p.1 p.2) =
        Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColorInf H t q.1 q.2 := by
      rw [hVmap, ← hmap_eq, Multiset.map_map]
      rfl
    convert hfin
  · intro h r
    rw [mwlEquivAt_def]; dsimp only
    have h' : (Finset.univ.val.map fun p : (Fin t → V) × (Fin t → V) ↦ mwlColorInf G t p.1 p.2) =
        Finset.univ.val.map fun q : (Fin t → W) × (Fin t → W) ↦ mwlColorInf H t q.1 q.2 := by
      convert h
    have hproj := congrArg (Multiset.map fun f : (k : ℕ) → MWLColor t k ↦ f r) h'
    simpa [Multiset.map_map, Function.comp_def, mwlColorInf] using hproj

end MWLAlgorithm

end Papers.arxiv_2302_10538
