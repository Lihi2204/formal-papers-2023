module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "(weakly) (s,n)-closed
   hyperideals", arXiv:2305.13502, https://arxiv.org/abs/2305.13502. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13502.Defs
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Sharp Repaired Theorems (`arXiv:2305.13502`)

This module formalizes counterexamples and sharp repaired theorems for all six repairable
source discrepancies in Mahdi Anbarloei, *"(weakly) $(s,n)$-closed hyperideals"*
(`arXiv:2305.13502`).

## Main declarations

1. **Corollary 5**: `cor5_counterexample` (non-unital `DiscreteMulHyper (2ℤ)`) and
   `cor5_of_identity` (pairwise coprime `(s, n)`-closed hyperideals under `IsHyperringIdentity`).
2. **Theorem 6**: `thm6_counterexample` (characteristic-`2` `16`-element ring) and
   `thm6_repaired` (`a ∘ b + a ∘ b ⊆ Q` for all `a, b ∈ P`).
3. **Theorem 7**: `thm7_counterexample` (`ScaledMulHyper ℤ {1, 3}`) and
   `thm7_of_gammaSat` / `thm7_of_isStrongCHyperideal` (`γ*`-saturation equivalence).
4. **Remark 0**: `remark0_counterexample` (`DiscreteMulHyper ℤ`) and
   `remark0_repaired` (antitone `ω` vs monotone `Ω`).
5. **Theorem 19**: `thm19_counterexample` (`4`-element non-strongly-distributive
   hyperring) and `thm19_of_nilpotents_sub_mem` / `thm19_of_isStrongDistributive`.
6. **Theorem `homo (1)`**: `thmHomo_left_counterexample` (non-proper preimage)
   and `isProper_comap_iff_not_range_subset` / `thmHomo_left_repaired`.

## Source correspondence

- `main.tex`: Corollary 5 (L142–L144), Theorem 6 (L145–L150),
  Theorem 7 (L163–L172), Remark 0 (L205–L207), Theorem 19 (L272–L277), and Theorem `homo` (1)
  (L325–L338).

## Formalization Notes

Each of the six results above has a missing hypothesis or reversed inequality in the source
manuscript; this module provides an explicit counterexample and a sharp repaired theorem for
every case.
-/

public section

namespace Papers.arxiv_2305_13502

open PaperLib.Hyperring
open scoped Pointwise

/-! ### 1. Corollary 5: Counterexample Without Identity and Sharp Repair With Identity -/

private structure EvenInt where
  val : ℤ
  two_dvd : (2 : ℤ) ∣ val

private lemma EvenInt.ext {a b : EvenInt} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

private instance : Zero EvenInt := ⟨⟨0, dvd_zero 2⟩⟩
private instance : Add EvenInt := ⟨fun a b ↦ ⟨a.val + b.val, dvd_add a.two_dvd b.two_dvd⟩⟩
private instance : Neg EvenInt := ⟨fun a ↦ ⟨-a.val, dvd_neg.mpr a.two_dvd⟩⟩
private instance : Sub EvenInt := ⟨fun a b ↦ ⟨a.val - b.val, dvd_sub a.two_dvd b.two_dvd⟩⟩
private instance : Mul EvenInt :=
  ⟨fun a b ↦ ⟨a.val * b.val, dvd_mul_of_dvd_left a.two_dvd b.val⟩⟩
private instance : SMul ℕ EvenInt :=
  ⟨fun n a ↦ ⟨(n : ℤ) * a.val, dvd_mul_of_dvd_right a.two_dvd _⟩⟩
private instance : SMul ℤ EvenInt :=
  ⟨fun n a ↦ ⟨n * a.val, dvd_mul_of_dvd_right a.two_dvd _⟩⟩

private instance : NonUnitalCommRing EvenInt :=
  Function.Injective.nonUnitalCommRing EvenInt.val
    (fun _ _ h ↦ EvenInt.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def dvdEvenIdeal (n : ℤ) : Hyperideal (DiscreteMulHyper EvenInt) where
  carrier := {x | n ∣ x.val.val}
  zero_mem' := dvd_zero n
  add_mem' := dvd_add
  neg_mem' := dvd_neg.mpr
  hmul_mem_left' := fun {r _} hx _ hz ↦ by
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
    rw [hz]
    exact dvd_mul_of_dvd_right hx r.val.val
  hmul_mem_right' := fun {r _} hx _ hz ↦ by
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
    rw [hz]
    exact dvd_mul_of_dvd_left hx r.val.val

private lemma evenInt_hpow_two (a : DiscreteMulHyper EvenInt) :
    hpow a 2 = ({⟨a.val * a.val⟩} : Set (DiscreteMulHyper EvenInt)) := by
  rw [hpow_two, DiscreteMulHyper.hmul_mk]

private lemma evenInt_hpow_three (a : DiscreteMulHyper EvenInt) :
    hpow a 3 = ({⟨a.val * a.val * a.val⟩} : Set (DiscreteMulHyper EvenInt)) := by
  have h3 : (3 : ℕ+) = (2 : ℕ+) + 1 := rfl
  rw [h3, hpow_add_one, evenInt_hpow_two, hmulRight_singleton, DiscreteMulHyper.hmul_mk]

private lemma three_dvd_of_cube {a : ℤ} (h : (3 : ℤ) ∣ a * a * a) : (3 : ℤ) ∣ a := by
  have hmod : (a * a * a) % 3 = ((a % 3) * (a % 3) * (a % 3)) % 3 := by
    simp only [Int.mul_emod, Int.emod_emod]
  have h0 : (a * a * a) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [h0] at hmod
  have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hr with ha | ha | ha <;> rw [ha] at hmod <;> omega

/-- Disproof of Corollary 5 without an identity element: in `DiscreteMulHyper`
on the even integers `2ℤ`, `Q₁ = 4ℤ` and `Q₂ = 6ℤ` are coprime `(3, 2)`-closed strong
`C`-hyperideals, yet `hyperidealMul Q₁ Q₂` is not `(3, 2)`-closed (witnessed by `6`). -/
theorem cor5_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : CommMultiplicativeHyperring G)
    (_ : HyperringZeroAbsorb G)
      (Q₁ Q₂ : Hyperideal G),
      IsStrongCHyperideal Q₁ ∧ IsStrongCHyperideal Q₂ ∧
      IsSNClosed Q₁ 3 2 ∧ IsSNClosed Q₂ 3 2 ∧ Q₁ ⊔ Q₂ = ⊤ ∧
      ¬ IsSNClosed (hyperidealMul Q₁ Q₂) 3 2 := by
  let Q₁ := dvdEvenIdeal 4
  let Q₂ := dvdEvenIdeal 6
  let K := dvdEvenIdeal 24
  have hQ₁_proper : Q₁.IsProper := by
    rw [Hyperideal.isProper_iff_exists_not_mem]
    refine ⟨⟨⟨2, dvd_refl 2⟩⟩, ?_⟩
    change ¬ ((4 : ℤ) ∣ 2)
    omega
  have hQ₂_proper : Q₂.IsProper := by
    rw [Hyperideal.isProper_iff_exists_not_mem]
    refine ⟨⟨⟨2, dvd_refl 2⟩⟩, ?_⟩
    change ¬ ((6 : ℤ) ∣ 2)
    omega
  have hQ₁_closed : IsSNClosed Q₁ 3 2 := by
    rw [isSNClosed_iff]
    refine ⟨hQ₁_proper, fun a _ ↦ ?_⟩
    rw [evenInt_hpow_two, Set.singleton_subset_iff]
    rcases a.val.two_dvd with ⟨k, hk⟩
    change (4 : ℤ) ∣ a.val.val * a.val.val
    rw [hk]
    exact ⟨k * k, by ring⟩
  have hQ₂_closed : IsSNClosed Q₂ 3 2 := by
    rw [isSNClosed_iff]
    refine ⟨hQ₂_proper, fun a ha ↦ ?_⟩
    rw [evenInt_hpow_three, Set.singleton_subset_iff] at ha
    rw [evenInt_hpow_two, Set.singleton_subset_iff]
    change (6 : ℤ) ∣ a.val.val * a.val.val * a.val.val at ha
    have h3 : (3 : ℤ) ∣ a.val.val := three_dvd_of_cube (dvd_trans ⟨2, by ring⟩ ha)
    have h2 : (2 : ℤ) ∣ a.val.val := a.val.two_dvd
    have h6 : (6 : ℤ) ∣ a.val.val := by omega
    exact dvd_mul_of_dvd_left h6 a.val.val
  have hcop : Q₁ ⊔ Q₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Hyperideal.mem_sup]
    rcases x.val.two_dvd with ⟨k, hk⟩
    refine ⟨⟨⟨-4 * k, ⟨-2 * k, by ring⟩⟩⟩, ⟨-k, by ring⟩,
      ⟨⟨6 * k, ⟨3 * k, by ring⟩⟩⟩, ⟨k, by ring⟩, ?_⟩
    apply DiscreteMulHyper.equiv.symm.injective
    apply EvenInt.ext
    change -4 * k + 6 * k = x.val.val
    omega
  have hmul_le : hyperidealMul Q₁ Q₂ ≤ K := by
    rw [hyperidealMul_le_iff]
    rintro z hz
    rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, huv⟩
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at huv
    rw [huv]
    change (4 : ℤ) ∣ u.val.val at hu
    change (6 : ℤ) ∣ v.val.val at hv
    change (24 : ℤ) ∣ u.val.val * v.val.val
    rcases hu with ⟨a, ha⟩
    rcases hv with ⟨b, hb⟩
    rw [ha, hb]
    exact ⟨a * b, by ring⟩
  have hnot : ¬ IsSNClosed (hyperidealMul Q₁ Q₂) 3 2 := by
    intro hcl
    let six : DiscreteMulHyper EvenInt := ⟨⟨6, ⟨3, by ring⟩⟩⟩
    have h6_3 : hpow six 3 ⊆ (hyperidealMul Q₁ Q₂ : Set (DiscreteMulHyper EvenInt)) := by
      rw [evenInt_hpow_three, Set.singleton_subset_iff]
      apply hmulSet_subset_hyperidealMul
      rw [mem_hmulSet_iff]
      refine ⟨⟨⟨12, ⟨6, by ring⟩⟩⟩, ⟨3, by ring⟩, ⟨⟨18, ⟨9, by ring⟩⟩⟩, ⟨3, by ring⟩, ?_⟩
      rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff]
      apply DiscreteMulHyper.equiv.symm.injective
      apply EvenInt.ext
      change (6 : ℤ) * 6 * 6 = 12 * 18
      ring
    have h6_2 := (isSNClosed_iff.mp hcl).2 six h6_3
    rw [evenInt_hpow_two, Set.singleton_subset_iff] at h6_2
    have hmemK : (⟨six.val * six.val⟩ : DiscreteMulHyper EvenInt) ∈ K := hmul_le h6_2
    change (24 : ℤ) ∣ 6 * 6 at hmemK
    omega
  exact ⟨DiscreteMulHyper EvenInt, inferInstance, inferInstance, inferInstance, Q₁, Q₂,
    isStrongCHyperideal_discrete Q₁, isStrongCHyperideal_discrete Q₂,
    hQ₁_closed, hQ₂_closed, hcop, hnot⟩

private lemma sup_hyperidealMul_eq_top {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {Q A B : Hyperideal G} (hA : Q ⊔ A = ⊤) (hB : Q ⊔ B = ⊤) :
    Q ⊔ hyperidealMul A B = ⊤ := by
  have h1A : (1 : G) ∈ Q ⊔ A := hA ▸ Hyperideal.mem_top 1
  have h1B : (1 : G) ∈ Q ⊔ B := hB ▸ Hyperideal.mem_top 1
  rcases Hyperideal.mem_sup.mp h1A with ⟨q₁, hq₁, a, ha, hqa⟩
  rcases Hyperideal.mem_sup.mp h1B with ⟨q₂, hq₂, b, hb, hqb⟩
  have h11 : (1 : G) ∈ HyperMul.hmul (q₁ + a) (q₂ + b) := by
    rw [hqa, hqb]
    exact IsHyperringIdentity.one_mem_hmul 1
  rcases MultiplicativeHyperring.add_hmul_subset (q₂ + b) q₁ a h11 with
    ⟨s₁, hs₁, s₂, hs₂, hs12⟩
  rcases MultiplicativeHyperring.hmul_add_subset q₁ q₂ b hs₁ with
    ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  rcases MultiplicativeHyperring.hmul_add_subset a q₂ b hs₂ with
    ⟨u₃, hu₃, u₄, hu₄, hu34⟩
  have h1_mem : (1 : G) ∈ Q ⊔ hyperidealMul A B := by
    rw [Hyperideal.mem_sup]
    refine ⟨u₁ + u₂ + u₃, ?_, u₄, ?_, ?_⟩
    · exact Q.add_mem (Q.add_mem (Q.hmul_subset_right hq₁ q₂ hu₁)
        (Q.hmul_subset_right hq₁ b hu₂)) (Q.hmul_subset_left a hq₂ hu₃)
    · exact hmulSet_subset_hyperidealMul A B (mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hu₄⟩)
    · dsimp only at hs12 hu12 hu34
      rw [← hs12, ← hu12, ← hu34]
      abel
  rw [eq_top_iff]
  intro x _
  exact (Q ⊔ hyperidealMul A B).hmul_subset_left x h1_mem (IsHyperringIdentity.mem_hmul_one x)

private lemma sup_hyperidealProd_eq_top {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {Q Q' : Hyperideal G} {Qs : List (Hyperideal G)}
    (hcop : ∀ R ∈ Q' :: Qs, Q ⊔ R = ⊤) :
    Q ⊔ hyperidealProd Q' Qs = ⊤ := by
  induction Qs generalizing Q' with
  | nil => rw [hyperidealProd_nil]; exact hcop Q' (by simp)
  | cons R Rs ih =>
    rw [hyperidealProd_cons]
    exact sup_hyperidealMul_eq_top (hcop Q' (by simp)) (ih fun T hT ↦ hcop T (by simp [hT]))

private lemma hyperidealMul_eq_inf_of_sup_eq_top {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {Q K : Hyperideal G} (hcop : Q ⊔ K = ⊤) :
    hyperidealMul Q K = Q ⊓ K := by
  refine le_antisymm (le_inf (hyperidealMul_le_left Q K) (hyperidealMul_le_right Q K)) ?_
  intro x hx
  rw [Hyperideal.mem_inf] at hx
  rcases hx with ⟨hxQ, hxK⟩
  have h1 : (1 : G) ∈ Q ⊔ K := hcop ▸ Hyperideal.mem_top 1
  rcases Hyperideal.mem_sup.mp h1 with ⟨q, hq, k, hk, hqk⟩
  have hx1 : x ∈ HyperMul.hmul x (q + k) := hqk ▸ IsHyperringIdentity.mem_hmul_one x
  rcases MultiplicativeHyperring.hmul_add_subset x q k hx1 with ⟨u, hu, v, hv, huv⟩
  have hu' : u ∈ HyperMul.hmul q x := by rwa [CommMultiplicativeHyperring.hmul_comm]
  dsimp only at huv
  rw [← huv]
  exact (hyperidealMul Q K).add_mem
    (hmulSet_subset_hyperidealMul Q K (mem_hmulSet_iff.mpr ⟨q, hq, x, hxK, hu'⟩))
    (hmulSet_subset_hyperidealMul Q K (mem_hmulSet_iff.mpr ⟨x, hxQ, k, hk, hv⟩))

private lemma isSNClosed_inf {G : Type*} [AddCommGroup G] [HyperMul G] {Q K : Hyperideal G}
    {s n : ℕ+} (hQ : IsSNClosed Q s n) (hK : IsSNClosed K s n) :
    IsSNClosed (Q ⊓ K) s n := by
  rw [isSNClosed_iff] at hQ hK ⊢
  refine ⟨?_, fun a ha ↦ ?_⟩
  · intro htop
    exact hQ.1 (top_le_iff.mp (htop ▸ inf_le_left))
  · intro z hz
    rw [Hyperideal.coe_inf, Set.mem_inter_iff]
    exact ⟨hQ.2 a (ha.trans (by simp [Hyperideal.coe_inf])) hz,
      hK.2 a (ha.trans (by simp [Hyperideal.coe_inf])) hz⟩

/-- Sharp repair of Corollary 5: in a commutative multiplicative hyperring with
(weak) identity `1`, any finite nonempty product of pairwise coprime `(s, n)`-closed
hyperideals is `(s, n)`-closed. -/
theorem cor5_of_identity {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {s n : ℕ+} {Q : Hyperideal G} {Qs : List (Hyperideal G)}
    (hQ : IsSNClosed Q s n) (hQs : ∀ R ∈ Qs, IsSNClosed R s n)
    (hcop : (Q :: Qs).Pairwise fun A B ↦ A ⊔ B = ⊤) :
    IsSNClosed (hyperidealProd Q Qs) s n := by
  induction Qs generalizing Q with
  | nil => simpa using hQ
  | cons Q' Qs ih =>
    rw [hyperidealProd_cons]
    rcases List.pairwise_cons.mp hcop with ⟨hhead, htail⟩
    have hK_sn : IsSNClosed (hyperidealProd Q' Qs) s n :=
      ih (hQs Q' (by simp)) (fun R hR ↦ hQs R (by simp [hR])) htail
    rw [hyperidealMul_eq_inf_of_sup_eq_top (sup_hyperidealProd_eq_top hhead)]
    exact isSNClosed_inf hQ hK_sn

/-! ### 2. Theorem 6: Characteristic-2 Counterexample and Sharp Repaired Conclusion -/

private structure ZMod2Dual2 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  c12 : ZMod 2
  deriving DecidableEq

private lemma ZMod2Dual2.ext {a b : ZMod2Dual2}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h12 : a.c12 = b.c12) :
    a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h0, h1, h2, h12⟩

private instance : Zero ZMod2Dual2 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One ZMod2Dual2 := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add ZMod2Dual2 :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c12 + b.c12⟩⟩
private instance : Neg ZMod2Dual2 := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2, -a.c12⟩⟩
private instance : Sub ZMod2Dual2 :=
  ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c12 - b.c12⟩⟩
private instance : Mul ZMod2Dual2 :=
  ⟨fun a b ↦
    { c0 := a.c0 * b.c0
      c1 := a.c0 * b.c1 + a.c1 * b.c0
      c2 := a.c0 * b.c2 + a.c2 * b.c0
      c12 := a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0 }⟩
private instance : SMul ℕ ZMod2Dual2 :=
  ⟨fun n a ↦ ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c12⟩⟩
private instance : SMul ℤ ZMod2Dual2 :=
  ⟨fun n a ↦ ⟨n • a.c0, n • a.c1, n • a.c2, n • a.c12⟩⟩

private instance : CommRing ZMod2Dual2 where
  add_assoc _ _ _ := by apply ZMod2Dual2.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply ZMod2Dual2.ext <;> exact zero_add _
  add_zero _ := by apply ZMod2Dual2.ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by apply ZMod2Dual2.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply ZMod2Dual2.ext <;> exact succ_nsmul _ _
  add_comm _ _ := by apply ZMod2Dual2.ext <;> exact add_comm _ _
  one_mul a := by
    apply ZMod2Dual2.ext
    · change 1 * a.c0 = a.c0; ring
    · change 1 * a.c1 + 0 * a.c0 = a.c1; ring
    · change 1 * a.c2 + 0 * a.c0 = a.c2; ring
    · change 1 * a.c12 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c12; ring
  mul_one a := by
    apply ZMod2Dual2.ext
    · change a.c0 * 1 = a.c0; ring
    · change a.c0 * 0 + a.c1 * 1 = a.c1; ring
    · change a.c0 * 0 + a.c2 * 1 = a.c2; ring
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c12 * 1 = a.c12; ring
  zero_mul a := by
    apply ZMod2Dual2.ext
    · change 0 * a.c0 = 0; ring
    · change 0 * a.c1 + 0 * a.c0 = 0; ring
    · change 0 * a.c2 + 0 * a.c0 = 0; ring
    · change 0 * a.c12 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
  mul_zero a := by
    apply ZMod2Dual2.ext
    · change a.c0 * 0 = 0; ring
    · change a.c0 * 0 + a.c1 * 0 = 0; ring
    · change a.c0 * 0 + a.c2 * 0 = 0; ring
    · change a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c12 * 0 = 0; ring
  mul_assoc a b c := by
    apply ZMod2Dual2.ext
    · change (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c0); ring
    · change (a.c0 * b.c0) * c.c12 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c2 +
          (a.c0 * b.c2 + a.c2 * b.c0) * c.c1 +
          (a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c12 + b.c1 * c.c2 + b.c2 * c.c1 + b.c12 * c.c0) +
          a.c1 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c1 + b.c1 * c.c0) +
          a.c12 * (b.c0 * c.c0)
      ring
  left_distrib a b c := by
    apply ZMod2Dual2.ext
    · change a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    · change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
    · change a.c0 * (b.c2 + c.c2) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c2 * c.c0); ring
    · change a.c0 * (b.c12 + c.c12) + a.c1 * (b.c2 + c.c2) + a.c2 * (b.c1 + c.c1) +
          a.c12 * (b.c0 + c.c0) =
        (a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0) +
          (a.c0 * c.c12 + a.c1 * c.c2 + a.c2 * c.c1 + a.c12 * c.c0)
      ring
  right_distrib a b c := by
    apply ZMod2Dual2.ext
    · change (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    · change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
    · change (a.c0 + b.c0) * c.c2 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c2 * c.c0); ring
    · change (a.c0 + b.c0) * c.c12 + (a.c1 + b.c1) * c.c2 + (a.c2 + b.c2) * c.c1 +
          (a.c12 + b.c12) * c.c0 =
        (a.c0 * c.c12 + a.c1 * c.c2 + a.c2 * c.c1 + a.c12 * c.c0) +
          (b.c0 * c.c12 + b.c1 * c.c2 + b.c2 * c.c1 + b.c12 * c.c0)
      ring
  mul_comm a b := by
    apply ZMod2Dual2.ext
    · change a.c0 * b.c0 = b.c0 * a.c0; ring
    · change a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
    · change a.c0 * b.c2 + a.c2 * b.c0 = b.c0 * a.c2 + b.c2 * a.c0; ring
    · change a.c0 * b.c12 + a.c1 * b.c2 + a.c2 * b.c1 + a.c12 * b.c0 =
        b.c0 * a.c12 + b.c1 * a.c2 + b.c2 * a.c1 + b.c12 * a.c0
      ring
  zsmul := (· • ·)
  zsmul_zero' _ := by apply ZMod2Dual2.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply ZMod2Dual2.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply ZMod2Dual2.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by apply ZMod2Dual2.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply ZMod2Dual2.ext <;> exact sub_eq_add_neg _ _

private instance : Nontrivial ZMod2Dual2 :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 : (1 : ZMod 2) = 0 := congrArg ZMod2Dual2.c0 h
    exact one_ne_zero h0⟩⟩

/-- Disproof of Theorem 6 in characteristic `2`: in `DiscreteMulHyper R` for the
`16`-element commutative ring `R = (ZMod 2)[x, y] / (x^2, y^2)`, `Q = ⊥` is a `(3, 2)`-closed
strong `C`-hyperideal and `P = ⟨x, y⟩` satisfies `P^3 ≤ Q`, yet `P^2 ⊔ P^2 ≤ Q` fails. -/
theorem thm6_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : CommMultiplicativeHyperring G)
    (_ : HyperringZeroAbsorb G)
      (_ : One G) (_ : IsScalarHyperringIdentity G)
      (P Q : Hyperideal G),
      IsStrongCHyperideal Q ∧ IsSNClosed Q 3 2 ∧
      hyperidealPow P 3 ≤ Q ∧ ¬ (hyperidealPow P 2 ⊔ hyperidealPow P 2 ≤ Q) := by
  let P : Hyperideal (DiscreteMulHyper ZMod2Dual2) :=
    { carrier := {a | a.val.c0 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by change _ + _ = (0 : ZMod 2); rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by change -_ = (0 : ZMod 2); rw [ha, neg_zero]
      hmul_mem_left' := fun {r _} hx _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        change r.val.c0 * _ = (0 : ZMod 2)
        rw [hx, mul_zero]
      hmul_mem_right' := fun {r _} hx _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        change _ * r.val.c0 = (0 : ZMod 2)
        rw [hx, zero_mul] }
  let K : Hyperideal (DiscreteMulHyper ZMod2Dual2) :=
    { carrier := {a | a.val.c0 = 0 ∧ a.val.c1 = 0 ∧ a.val.c2 = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩ ↦
        ⟨by change _ + _ = (0 : ZMod 2); rw [ha0, hb0, add_zero],
         by change _ + _ = (0 : ZMod 2); rw [ha1, hb1, add_zero],
         by change _ + _ = (0 : ZMod 2); rw [ha2, hb2, add_zero]⟩
      neg_mem' := fun ⟨ha0, ha1, ha2⟩ ↦
        ⟨by change -_ = (0 : ZMod 2); rw [ha0, neg_zero],
         by change -_ = (0 : ZMod 2); rw [ha1, neg_zero],
         by change -_ = (0 : ZMod 2); rw [ha2, neg_zero]⟩
      hmul_mem_left' := fun {r _} ⟨hx0, hx1, hx2⟩ _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        refine ⟨by change r.val.c0 * _ = (0 : ZMod 2); rw [hx0, mul_zero], ?_, ?_⟩
        · change r.val.c0 * _ + r.val.c1 * _ = (0 : ZMod 2)
          rw [hx0, hx1, mul_zero, mul_zero, add_zero]
        · change r.val.c0 * _ + r.val.c2 * _ = (0 : ZMod 2)
          rw [hx0, hx2, mul_zero, mul_zero, add_zero]
      hmul_mem_right' := fun {r _} ⟨hx0, hx1, hx2⟩ _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        refine ⟨by change _ * r.val.c0 = (0 : ZMod 2); rw [hx0, zero_mul], ?_, ?_⟩
        · change _ * r.val.c1 + _ * r.val.c0 = (0 : ZMod 2)
          rw [hx0, hx1, zero_mul, zero_mul, add_zero]
        · change _ * r.val.c2 + _ * r.val.c0 = (0 : ZMod 2)
          rw [hx0, hx2, zero_mul, zero_mul, add_zero] }
  let Q : Hyperideal (DiscreteMulHyper ZMod2Dual2) := ⊥
  have hQ_closed : IsSNClosed Q 3 2 := by
    rw [isSNClosed_iff]
    refine ⟨Hyperideal.isProper_bot, fun a ha ↦ ?_⟩
    rw [discrete_hpow_mk, Set.singleton_subset_iff] at ha
    rw [discrete_hpow_mk, Set.singleton_subset_iff]
    change (⟨a.val ^ 3⟩ : DiscreteMulHyper ZMod2Dual2) ∈ (⊥ : Hyperideal _) at ha
    rw [Hyperideal.mem_bot] at ha
    have h3 : a.val ^ 3 = 0 := congrArg DiscreteMulHyper.val ha
    have h0 : a.val.c0 = 0 := by
      have hc0 : (a.val ^ 3).c0 = 0 := congrArg ZMod2Dual2.c0 h3
      have hpow0 : (a.val ^ 3).c0 = a.val.c0 ^ 3 := by
        rw [pow_succ, pow_succ, pow_one]
        change (a.val.c0 * a.val.c0) * a.val.c0 = a.val.c0 ^ 3
        ring
      rw [hpow0] at hc0
      have hcases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases hcases a.val.c0 with h0 | h1
      · exact h0
      · exfalso; rw [h1] at hc0; revert hc0; decide
    have hsq : a.val ^ 2 = 0 := by
      rw [pow_two]
      apply ZMod2Dual2.ext
      · change a.val.c0 * a.val.c0 = 0; rw [h0, mul_zero]
      · change a.val.c0 * a.val.c1 + a.val.c1 * a.val.c0 = 0
        rw [h0, zero_mul, mul_zero, add_zero]
      · change a.val.c0 * a.val.c2 + a.val.c2 * a.val.c0 = 0
        rw [h0, zero_mul, mul_zero, add_zero]
      · change a.val.c0 * a.val.c12 + a.val.c1 * a.val.c2 +
            a.val.c2 * a.val.c1 + a.val.c12 * a.val.c0 = 0
        rw [h0, zero_mul, mul_zero, zero_add, add_zero]
        have h2 : ∀ u : ZMod 2, u + u = 0 := by decide
        rw [mul_comm a.val.c2 a.val.c1, h2]
    change (⟨a.val ^ ((2 : ℕ+) : ℕ)⟩ : DiscreteMulHyper ZMod2Dual2) ∈ (⊥ : Hyperideal _)
    rw [Hyperideal.mem_bot]
    exact congrArg DiscreteMulHyper.mk hsq
  have hP2_le : hyperidealPow P 2 ≤ K := by
    have h2 : (2 : ℕ+) = 1 + 1 := rfl
    rw [h2, hyperidealPow_add_one, hyperidealPow_one, hyperidealMul_le_iff]
    rintro z hz
    rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, huv⟩
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at huv
    rw [huv]
    change u.val.c0 = 0 at hu
    change v.val.c0 = 0 at hv
    refine ⟨by change u.val.c0 * v.val.c0 = 0; rw [hu, zero_mul], ?_, ?_⟩
    · change u.val.c0 * v.val.c1 + u.val.c1 * v.val.c0 = 0
      rw [hu, hv, zero_mul, mul_zero, add_zero]
    · change u.val.c0 * v.val.c2 + u.val.c2 * v.val.c0 = 0
      rw [hu, hv, zero_mul, mul_zero, add_zero]
  have hP3_le : hyperidealPow P 3 ≤ Q := by
    have h3 : (3 : ℕ+) = 2 + 1 := rfl
    rw [h3, hyperidealPow_add_one]
    refine (hyperidealMul_mono hP2_le le_rfl).trans ?_
    rw [hyperidealMul_le_iff]
    rintro z hz
    rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, huv⟩
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at huv
    rw [huv, SetLike.mem_coe]
    dsimp only [Q]
    rw [Hyperideal.mem_bot]
    rcases hu with ⟨hu0, hu1, hu2⟩
    change v.val.c0 = 0 at hv
    apply congrArg DiscreteMulHyper.mk
    apply ZMod2Dual2.ext
    · change u.val.c0 * v.val.c0 = 0; rw [hu0, zero_mul]
    · change u.val.c0 * v.val.c1 + u.val.c1 * v.val.c0 = 0
      rw [hu0, hv, zero_mul, mul_zero, add_zero]
    · change u.val.c0 * v.val.c2 + u.val.c2 * v.val.c0 = 0
      rw [hu0, hv, zero_mul, mul_zero, add_zero]
    · change u.val.c0 * v.val.c12 + u.val.c1 * v.val.c2 +
          u.val.c2 * v.val.c1 + u.val.c12 * v.val.c0 = 0
      rw [hu0, hu1, hu2, hv]
      ring
  have hnot : ¬ (hyperidealPow P 2 ⊔ hyperidealPow P 2 ≤ Q) := by
    intro hle
    let x : DiscreteMulHyper ZMod2Dual2 := ⟨⟨0, 1, 0, 0⟩⟩
    let y : DiscreteMulHyper ZMod2Dual2 := ⟨⟨0, 0, 1, 0⟩⟩
    let xy : DiscreteMulHyper ZMod2Dual2 := ⟨⟨0, 0, 0, 1⟩⟩
    have hxy_mul : xy ∈ HyperMul.hmul x y := by
      rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff]
      apply congrArg DiscreteMulHyper.mk
      apply ZMod2Dual2.ext <;> rfl
    have hxy_P2 : xy ∈ hyperidealPow P 2 := by
      have h2 : (2 : ℕ+) = 1 + 1 := rfl
      rw [h2, hyperidealPow_add_one, hyperidealPow_one]
      exact hmulSet_subset_hyperidealMul P P (mem_hmulSet_iff.mpr ⟨x, rfl, y, rfl, hxy_mul⟩)
    have hxy_Q : xy ∈ Q := hle ((le_sup_left : hyperidealPow P 2 ≤ _) hxy_P2)
    rw [Hyperideal.mem_bot] at hxy_Q
    exact one_ne_zero (congrArg (fun z ↦ z.val.c12) hxy_Q)
  exact ⟨DiscreteMulHyper ZMod2Dual2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    P, Q, isStrongCHyperideal_discrete Q, hQ_closed, hP3_le, hnot⟩

/-- Sharp repair of Theorem 6: if `Q` is an `(s, 2)`-closed strong
`C`-hyperideal and `P^s ≤ Q`, then `a ∘ b + a ∘ b ⊆ Q` for all `a, b ∈ P`. -/
theorem thm6_repaired {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    {P Q : Hyperideal G}
    {s : ℕ+} (hQ_strong : IsStrongCHyperideal Q) (hQ_closed : IsSNClosed Q s 2)
    (hPs : hyperidealPow P s ≤ Q) :
    ∀ a ∈ P, ∀ b ∈ P, HyperMul.hmul a b + HyperMul.hmul a b ⊆ (Q : Set G) := by
  intro a ha b hb
  have hcl := (isSNClosed_iff.mp hQ_closed).2
  have ha2 : HyperMul.hmul a a ⊆ (Q : Set G) := by
    rw [← hpow_two]
    exact hcl a ((hpow_subset_hyperidealPow ha s).trans hPs)
  have hb2 : HyperMul.hmul b b ⊆ (Q : Set G) := by
    rw [← hpow_two]
    exact hcl b ((hpow_subset_hyperidealPow hb s).trans hPs)
  have hab2 : HyperMul.hmul (a + b) (a + b) ⊆ (Q : Set G) := by
    rw [← hpow_two]
    exact hcl (a + b) ((hpow_subset_hyperidealPow (P.add_mem ha hb) s).trans hPs)
  obtain ⟨c, hc⟩ := MultiplicativeHyperring.hmul_nonempty (a + b) (a + b)
  rcases MultiplicativeHyperring.add_hmul_subset (a + b) a b hc with ⟨s₁, hs₁, s₂, hs₂, hs12⟩
  rcases MultiplicativeHyperring.hmul_add_subset a a b hs₁ with ⟨u, hu, v, hv, huv⟩
  rcases MultiplicativeHyperring.hmul_add_subset b a b hs₂ with ⟨w, hw, z, hz, hwz⟩
  have hw' : w ∈ HyperMul.hmul a b := by rwa [CommMultiplicativeHyperring.hmul_comm]
  let d : G := v + w
  have hd_mem : d ∈ HyperMul.hmul a b + HyperMul.hmul a b := Set.add_mem_add hv hw'
  have hc_eq : c = d + (u + z) := by
    dsimp only at hs12 huv hwz
    rw [← hs12, ← huv, ← hwz]
    dsimp [d]
    abel
  have hdQ : d ∈ Q := by
    have hsub : c - (u + z) = d := by rw [hc_eq]; abel
    rw [← hsub]
    exact Q.sub_mem (hab2 hc) (Q.add_mem (ha2 hu) (hb2 hz))
  have hterm : gammaTermSet (a, [b]) [(a, [b])] = HyperMul.hmul a b + HyperMul.hmul a b := by
    rw [gammaTermSet_cons, gammaTermSet_nil, hmulList₁_singleton]
  rw [← hterm]
  rw [isStrongCHyperideal_def] at hQ_strong
  exact hQ_strong (a, [b]) [(a, [b])] ⟨d, hterm ▸ hd_mem, hdQ⟩

/-! ### 3. Theorem 7: Counterexample via `ScaledMulHyper ℤ {1, 3}` and Sharp Repairs -/

private lemma scaledMulHyper13_hmulList₁_dvd4 (r : ScaledMulHyper ℤ ({1, 3} : Set ℤ))
    (l : List (ScaledMulHyper ℤ ({1, 3} : Set ℤ))) :
    ∀ u ∈ hmulList₁ r l, ∀ v ∈ hmulList₁ r l,
      (((4 : ℤ) ∣ u.val ↔ (4 : ℤ) ∣ v.val) ∧ ((2 : ℤ) ∣ u.val ↔ (2 : ℤ) ∣ v.val)) := by
  have hdvd3 : ∀ m a : ℤ, a ∈ ({1, 3} : Set ℤ) →
      (((4 : ℤ) ∣ m * a ↔ (4 : ℤ) ∣ m) ∧ ((2 : ℤ) ∣ m * a ↔ (2 : ℤ) ∣ m)) := by
    intro m a ha
    rcases ha with rfl | ha3
    · simp
    · rw [Set.mem_singleton_iff.mp ha3]; omega
  induction l generalizing r with
  | nil =>
    intro u hu v hv
    rw [hmulList₁_nil, Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | cons x xs ih =>
    intro u hu v hv
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hu hv
    rcases hu with ⟨u', hu', huu'⟩
    rcases hv with ⟨v', hv', hvv'⟩
    rw [ScaledMulHyper.mem_hmul_iff] at huu' hvv'
    rcases huu' with ⟨a, ha, hua⟩
    rcases hvv' with ⟨b, hb, hvb⟩
    rw [hua, hvb]
    have ha' := hdvd3 (r.val * u'.val) a ha
    have hb' := hdvd3 (r.val * v'.val) b hb
    have hca : r.val * a * u'.val = r.val * u'.val * a := by ring
    have hcb : r.val * b * v'.val = r.val * v'.val * b := by ring
    rw [hca, hcb, ha'.1, hb'.1, ha'.2, hb'.2]
    rcases ih x u' hu' v' hv' with ⟨h4, h2⟩
    constructor
    · have hmod : r.val % 4 = 0 ∨ r.val % 4 = 2 ∨ r.val % 2 = 1 := by omega
      rcases hmod with hr0 | hr2 | hr1
      · constructor <;> intro _ <;> exact dvd_mul_of_dvd_left (by omega) _
      · let k := r.val / 4
        have hr_eq : r.val = 4 * k + 2 := by omega
        constructor <;> intro h
        · have h0 : (r.val * u'.val) % 4 = 0 := Int.emod_eq_zero_of_dvd h
          rw [Int.mul_emod, hr2] at h0
          have hv2 : (2 : ℤ) ∣ v'.val := h2.mp (by omega)
          rcases hv2 with ⟨m, hm⟩
          refine ⟨(2 * k + 1) * m, ?_⟩
          rw [hr_eq, hm]; ring
        · have h0 : (r.val * v'.val) % 4 = 0 := Int.emod_eq_zero_of_dvd h
          rw [Int.mul_emod, hr2] at h0
          have hu2 : (2 : ℤ) ∣ u'.val := h2.mpr (by omega)
          rcases hu2 with ⟨m, hm⟩
          refine ⟨(2 * k + 1) * m, ?_⟩
          rw [hr_eq, hm]; ring
      · have hr4 : r.val % 4 = 1 ∨ r.val % 4 = 3 := by omega
        constructor <;> intro h
        · have h0 : (r.val * u'.val) % 4 = 0 := Int.emod_eq_zero_of_dvd h
          rw [Int.mul_emod] at h0
          have hu4 : (4 : ℤ) ∣ u'.val := by
            rcases hr4 with h1 | h3
            · rw [h1] at h0; omega
            · rw [h3] at h0; omega
          exact dvd_mul_of_dvd_right (h4.mp hu4) _
        · have h0 : (r.val * v'.val) % 4 = 0 := Int.emod_eq_zero_of_dvd h
          rw [Int.mul_emod] at h0
          have hv4 : (4 : ℤ) ∣ v'.val := by
            rcases hr4 with h1 | h3
            · rw [h1] at h0; omega
            · rw [h3] at h0; omega
          exact dvd_mul_of_dvd_right (h4.mpr hv4) _
    · have hmul2 : ∀ p q : ℤ, (2 : ℤ) ∣ p * q ↔ (2 : ℤ) ∣ p ∨ (2 : ℤ) ∣ q := by
        intro p q
        have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
        have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1
        · simp [show (2 : ℤ) ∣ p by omega, show (2 : ℤ) ∣ q by omega,
            dvd_mul_of_dvd_left (show (2 : ℤ) ∣ p by omega) q]
        · simp [show (2 : ℤ) ∣ p by omega, dvd_mul_of_dvd_left (show (2 : ℤ) ∣ p by omega) q]
        · simp [show (2 : ℤ) ∣ q by omega, dvd_mul_of_dvd_right (show (2 : ℤ) ∣ q by omega) p]
        · have hm : (p * q) % 2 = 1 := by rw [Int.mul_emod, hp1, hq1]; norm_num
          omega
      rw [hmul2, hmul2, h2]

/-- Disproof of Theorem 7 without `γ*`-saturation: in
`ScaledMulHyper ℤ ({1, 3} : Set ℤ)` (which has a weak identity `1`), `Q = 4ℤ` is a proper
`C`-hyperideal whose projection `Q.toFundamentalIdeal` is `(2, 1)`-closed in `FundamentalRing G`,
yet `Q` itself is not `(2, 1)`-closed. -/
theorem thm7_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : CommMultiplicativeHyperring G)
    (_ : HyperringZeroAbsorb G)
      (_ : One G) (_ : IsHyperringIdentity G) (Q : Hyperideal G),
      Q.IsProper ∧ Q.IsCHyperideal ∧
      Q.toFundamentalIdeal ≠ ⊤ ∧
      (∀ q : FundamentalRing G,
        q ^ 2 ∈ Q.toFundamentalIdeal → q ^ 1 ∈ Q.toFundamentalIdeal) ∧
      ¬ IsSNClosed Q 2 1 := by
  let A : Set ℤ := {1, 3}
  have : Nonempty A := ⟨⟨1, Or.inl rfl⟩⟩
  have : IsHyperringIdentity (ScaledMulHyper ℤ A) :=
    ScaledMulHyper.isHyperringIdentity_of_one_mem (Or.inl rfl)
  let Q : Hyperideal (ScaledMulHyper ℤ A) :=
    { carrier := {x | (4 : ℤ) ∣ x.val}
      zero_mem' := dvd_zero 4
      add_mem' := dvd_add
      neg_mem' := dvd_neg.mpr
      hmul_mem_left' := fun {r _} hx _ hz ↦ by
        rw [ScaledMulHyper.mem_hmul_iff] at hz
        rcases hz with ⟨a, _, hz⟩
        change (4 : ℤ) ∣ _
        rw [hz]
        exact dvd_mul_of_dvd_right hx _
      hmul_mem_right' := fun {r _} hx _ hz ↦ by
        rw [ScaledMulHyper.mem_hmul_iff] at hz
        rcases hz with ⟨a, _, hz⟩
        change (4 : ℤ) ∣ _
        rw [hz]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx a) r.val }
  have hQ_proper : Q.IsProper := by
    rw [Hyperideal.isProper_iff_one_not_mem]
    change ¬ ((4 : ℤ) ∣ (1 : ScaledMulHyper ℤ A).val)
    rw [ScaledMulHyper.val_one]
    omega
  have hQ_C : Q.IsCHyperideal := by
    rintro r l ⟨u, huL, huQ⟩ v hvL
    exact (scaledMulHyper13_hmulList₁_dvd4 r l u huL v hvL).1.mp huQ
  have hmk3 : FundamentalRing.mk (⟨3⟩ : ScaledMulHyper ℤ A) =
      FundamentalRing.mk (1 : ScaledMulHyper ℤ A) := by
    rw [FundamentalRing.mk_eq_iff]
    refine Relation.EqvGen.rel _ _ ?_
    refine mem_hmul_gammaRel (x := (1 : ScaledMulHyper ℤ A)) (y := (1 : ScaledMulHyper ℤ A)) ?_ ?_
    · rw [ScaledMulHyper.mem_hmul_iff]
      refine ⟨3, Or.inr rfl, ?_⟩
      change (3 : ℤ) = (1 : ScaledMulHyper ℤ A).val * 3 * (1 : ScaledMulHyper ℤ A).val
      rw [ScaledMulHyper.val_one]; ring
    · rw [ScaledMulHyper.mem_hmul_iff]
      refine ⟨1, Or.inl rfl, ?_⟩
      rw [ScaledMulHyper.val_one]; ring
  have hmk2 : FundamentalRing.mk (⟨2⟩ : ScaledMulHyper ℤ A) = 0 := by
    have h2eq : (⟨2⟩ : ScaledMulHyper ℤ A) = ⟨3⟩ - 1 := by
      apply ScaledMulHyper.equiv.symm.injective
      change (2 : ℤ) = 3 - (1 : ScaledMulHyper ℤ A).val
      rw [ScaledMulHyper.val_one]; ring
    rw [h2eq, FundamentalRing.mk_sub, hmk3, sub_self]
  let f : ScaledMulHyper ℤ A →+ ZMod 2 :=
    { toFun := fun x ↦ (x.val : ZMod 2)
      map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; simp
      map_add' := fun x y ↦ by change ((x.val + y.val : ℤ) : ZMod 2) = _; simp }
  let φ : FundamentalRing (ScaledMulHyper ℤ A) →+* ZMod 2 :=
    FundamentalRing.ringHomOf f
      (fun x y z hz ↦ by
        rw [ScaledMulHyper.mem_hmul_iff] at hz
        rcases hz with ⟨a, ha, hz⟩
        change (z.val : ZMod 2) = (x.val : ZMod 2) * (y.val : ZMod 2)
        rw [hz]
        rcases ha with rfl | ha3
        · simp
        · rw [Set.mem_singleton_iff.mp ha3]
          simp only [Int.cast_mul, Int.cast_ofNat]
          rw [show (3 : ZMod 2) = 1 by decide, mul_one])
      (by change ((1 : ScaledMulHyper ℤ A).val : ZMod 2) = 1; rw [ScaledMulHyper.val_one]; simp)
  have hQ_fund_bot : Q.toFundamentalIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Hyperideal.mem_toFundamentalIdeal_iff] at hq
    rcases hq with ⟨x, hxQ, rfl⟩
    rw [Submodule.mem_bot]
    change (4 : ℤ) ∣ x.val at hxQ
    rcases hxQ with ⟨k, hk⟩
    have hx_smul : x = (2 * k) • (⟨2⟩ : ScaledMulHyper ℤ A) := by
      apply ScaledMulHyper.equiv.symm.injective
      change x.val = (2 * k) • (2 : ℤ)
      rw [smul_eq_mul]; omega
    rw [hx_smul, ← FundamentalRing.coe_mkAddMonoidHom, map_zsmul,
      FundamentalRing.coe_mkAddMonoidHom, hmk2, smul_zero]
  have hfund_dichotomy : ∀ q : FundamentalRing (ScaledMulHyper ℤ A), q = 0 ∨ q = 1 := by
    intro q
    induction q using FundamentalRing.induction_on with | h x =>
    have hmod : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left
      have hx : x = (x.val / 2) • (⟨2⟩ : ScaledMulHyper ℤ A) := by
        apply ScaledMulHyper.equiv.symm.injective
        change x.val = (x.val / 2) • (2 : ℤ); rw [smul_eq_mul]; omega
      rw [hx, ← FundamentalRing.coe_mkAddMonoidHom, map_zsmul,
        FundamentalRing.coe_mkAddMonoidHom, hmk2, smul_zero]
    · right
      have hx : x = (x.val / 2) • (⟨2⟩ : ScaledMulHyper ℤ A) + 1 := by
        apply ScaledMulHyper.equiv.symm.injective
        change x.val = (x.val / 2) • (2 : ℤ) + (1 : ScaledMulHyper ℤ A).val
        rw [ScaledMulHyper.val_one, smul_eq_mul]; omega
      rw [hx, FundamentalRing.mk_add, ← FundamentalRing.coe_mkAddMonoidHom, map_zsmul,
        FundamentalRing.coe_mkAddMonoidHom, hmk2, smul_zero, zero_add, FundamentalRing.mk_one]
  have hone_ne_zero : (1 : FundamentalRing (ScaledMulHyper ℤ A)) ≠ 0 := by
    intro h
    have h10 := congrArg φ h
    rw [map_one, map_zero] at h10
    exact one_ne_zero h10
  have hfund_ne_top : Q.toFundamentalIdeal ≠ ⊤ := by
    rw [hQ_fund_bot]
    intro htop
    have h1 : (1 : FundamentalRing (ScaledMulHyper ℤ A)) ∈ (⊥ : Ideal _) :=
      htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    exact hone_ne_zero h1
  have hfund_closed : ∀ q : FundamentalRing (ScaledMulHyper ℤ A),
      q ^ 2 ∈ Q.toFundamentalIdeal → q ^ 1 ∈ Q.toFundamentalIdeal := by
    intro q hq
    rw [hQ_fund_bot, Submodule.mem_bot] at hq ⊢
    rcases hfund_dichotomy q with rfl | rfl
    · simp
    · exfalso; rw [one_pow] at hq; exact hone_ne_zero hq
  have hnot_Q : ¬ IsSNClosed Q 2 1 := by
    intro hcl
    have h22 : hpow (⟨2⟩ : ScaledMulHyper ℤ A) 2 ⊆ (Q : Set (ScaledMulHyper ℤ A)) := by
      intro z hz
      rw [hpow_two, ScaledMulHyper.mem_hmul_iff] at hz
      rcases hz with ⟨a, _, hz⟩
      change (4 : ℤ) ∣ z.val
      rw [hz]
      exact ⟨a, by ring⟩
    have h21 := (isSNClosed_iff.mp hcl).2 ⟨2⟩ h22
    rw [hpow_one, Set.singleton_subset_iff] at h21
    change (4 : ℤ) ∣ 2 at h21
    omega
  exact ⟨ScaledMulHyper ℤ A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Q,
    hQ_proper, hQ_C, hfund_ne_top, hfund_closed, hnot_Q⟩

private lemma mk_pow_eq_of_mem_hpow {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {x y : G} {s : ℕ+} (hy : y ∈ hpow x s) :
    FundamentalRing.mk y = (FundamentalRing.mk x) ^ (s : ℕ) := by
  induction s using PNat.recOn generalizing y with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff] at hy
    rw [hy, PNat.one_coe, pow_one]
  | succ s ih =>
    rw [hpow_add_one, mem_hmulRight_iff] at hy
    rcases hy with ⟨u, hu, huy⟩
    rw [PNat.add_coe, PNat.one_coe, pow_succ, ← ih hu]
    exact (FundamentalRing.mk_mul_of_mem huy).symm

/-- Sharp repair of Theorem 7: equivalence between `(s, n)`-closedness of `Q` and
of `Q.toFundamentalIdeal` holds whenever `Q` is `γ*`-saturated. -/
theorem thm7_of_gammaSat {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {Q : Hyperideal G} {s n : ℕ+}
    (hsat : ∀ a b : G, gammaStar a b → a ∈ Q → b ∈ Q) :
    IsSNClosed Q s n ↔
      Q.toFundamentalIdeal ≠ ⊤ ∧
        ∀ q : FundamentalRing G,
          q ^ (s : ℕ) ∈ Q.toFundamentalIdeal → q ^ (n : ℕ) ∈ Q.toFundamentalIdeal := by
  have hproper_iff : Q.IsProper ↔ Q.toFundamentalIdeal ≠ ⊤ := by
    rw [Hyperideal.isProper_iff_one_not_mem]
    constructor
    · intro h1 htop
      apply h1
      have hmem : FundamentalRing.mk (1 : G) ∈ Q.toFundamentalIdeal := by
        rw [FundamentalRing.mk_one]
        exact htop ▸ Submodule.mem_top
      exact (Hyperideal.mk_mem_toFundamentalIdeal_iff hsat).mp hmem
    · intro hne h1
      apply hne
      rw [Submodule.eq_top_iff']
      intro q
      have h1_mem : (1 : FundamentalRing G) ∈ Q.toFundamentalIdeal := by
        rw [← FundamentalRing.mk_one]
        exact (Hyperideal.mk_mem_toFundamentalIdeal_iff hsat).mpr h1
      simpa using Q.toFundamentalIdeal.mul_mem_left q h1_mem
  have hpow_iff : ∀ (x : G) (k : ℕ+),
      hpow x k ⊆ (Q : Set G) ↔ (FundamentalRing.mk x) ^ (k : ℕ) ∈ Q.toFundamentalIdeal := by
    intro x k
    constructor
    · intro hsub
      obtain ⟨y, hy⟩ := hpow_nonempty x k
      rw [← mk_pow_eq_of_mem_hpow hy]
      exact (Hyperideal.mk_mem_toFundamentalIdeal_iff hsat).mpr (hsub hy)
    · intro hmem z hz
      rw [← mk_pow_eq_of_mem_hpow hz] at hmem
      exact (Hyperideal.mk_mem_toFundamentalIdeal_iff hsat).mp hmem
  rw [isSNClosed_iff]
  constructor
  · rintro ⟨hQ, hcl⟩
    refine ⟨hproper_iff.mp hQ, fun q hqs ↦ ?_⟩
    induction q using FundamentalRing.induction_on with | h x =>
    exact (hpow_iff x n).mp (hcl x ((hpow_iff x s).mpr hqs))
  · rintro ⟨hne, hcl⟩
    refine ⟨hproper_iff.mpr hne, fun x hxs ↦ ?_⟩
    exact (hpow_iff x n).mpr (hcl (FundamentalRing.mk x) ((hpow_iff x s).mp hxs))

/-- Sharp repair of Theorem 7 for strong `C`-hyperideals (which are
automatically `γ*`-saturated). -/
theorem thm7_of_isStrongCHyperideal {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] [One G]
    [IsHyperringIdentity G] {Q : Hyperideal G} {s n : ℕ+}
    (hQ : IsStrongCHyperideal Q) :
    IsSNClosed Q s n ↔
      Q.toFundamentalIdeal ≠ ⊤ ∧
        ∀ q : FundamentalRing G,
          q ^ (s : ℕ) ∈ Q.toFundamentalIdeal → q ^ (n : ℕ) ∈ Q.toFundamentalIdeal :=
  thm7_of_gammaSat fun _ _ hab ha ↦ hQ.gammaStar_mem hab ha

/-! ### 4. Remark 0: Antitone `ω` vs Monotone `Ω` -/

private def dvdIntIdeal (n : ℤ) : Hyperideal (DiscreteMulHyper ℤ) where
  carrier := {x | n ∣ x.val}
  zero_mem' := dvd_zero n
  add_mem' := dvd_add
  neg_mem' := dvd_neg.mpr
  hmul_mem_left' := fun {r _} hx _ hz ↦ by
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
    rw [hz]
    exact dvd_mul_of_dvd_right hx r.val
  hmul_mem_right' := fun {r _} hx _ hz ↦ by
    rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
    rw [hz]
    exact dvd_mul_of_dvd_left hx r.val

private lemma two_dvd_of_pow {a : ℤ} : ∀ {k : ℕ}, (2 : ℤ) ∣ a ^ k → k ≠ 0 → (2 : ℤ) ∣ a
  | 0, _, hne => absurd rfl hne
  | k + 1, h, _ => by
    rw [pow_succ] at h
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases ha with ha0 | ha1
    · omega
    · have hk : (a ^ k) % 2 = 0 ∨ (a ^ k) % 2 = 1 := by omega
      rcases hk with hk0 | hk1
      · by_cases hkz : k = 0
        · rw [hkz, pow_zero] at hk0; omega
        · exact two_dvd_of_pow (Int.dvd_iff_emod_eq_zero.mpr hk0) hkz
      · exfalso
        have hm : (a ^ k * a) % 2 = 1 := by rw [Int.mul_emod, hk1, ha1]; norm_num
        omega

/-- Disproof of the `ω` monotonicity direction in Remark 0: in
`DiscreteMulHyper ℤ`, `P = 4ℤ` and `Q = 2ℤ` satisfy `snClosedSet P ⊆ snClosedSet Q`, yet
`ω_P(2) = 2 > 1 = ω_Q(2)`. -/
theorem remark0_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : CommMultiplicativeHyperring G)
    (_ : HyperringZeroAbsorb G)
      (_ : One G) (_ : IsScalarHyperringIdentity G) (P Q : Hyperideal G),
      P.IsProper ∧ Q.IsProper ∧ snClosedSet P ⊆ snClosedSet Q ∧ ¬ (omega P 2 ≤ omega Q 2) := by
  let P := dvdIntIdeal 4
  let Q := dvdIntIdeal 2
  have hP_proper : P.IsProper := by
    rw [Hyperideal.isProper_iff_one_not_mem]
    change ¬ ((4 : ℤ) ∣ (1 : DiscreteMulHyper ℤ).val)
    rw [DiscreteMulHyper.val_one]; omega
  have hQ_proper : Q.IsProper := by
    rw [Hyperideal.isProper_iff_one_not_mem]
    change ¬ ((2 : ℤ) ∣ (1 : DiscreteMulHyper ℤ).val)
    rw [DiscreteMulHyper.val_one]; omega
  have hQ_all : ∀ s n : ℕ+, IsSNClosed Q s n := by
    intro s n
    rw [isSNClosed_iff]
    refine ⟨hQ_proper, fun a ha ↦ ?_⟩
    rw [discrete_hpow_mk, Set.singleton_subset_iff] at ha
    rw [discrete_hpow_mk, Set.singleton_subset_iff]
    change (2 : ℤ) ∣ a.val ^ (s : ℕ) at ha
    change (2 : ℤ) ∣ a.val ^ (n : ℕ)
    exact dvd_pow (two_dvd_of_pow ha (Nat.pos_iff_ne_zero.mp s.pos))
      (Nat.pos_iff_ne_zero.mp n.pos)
  have hsub : snClosedSet P ⊆ snClosedSet Q := by
    rintro ⟨s, n⟩ _
    rw [mem_snClosedSet_iff]
    exact hQ_all s n
  have hP_not_21 : ¬ IsSNClosed P 2 1 := by
    intro hcl
    have h22 : hpow (⟨2⟩ : DiscreteMulHyper ℤ) 2 ⊆ (P : Set (DiscreteMulHyper ℤ)) := by
      rw [discrete_hpow_mk, Set.singleton_subset_iff]
      change (4 : ℤ) ∣ (2 : ℤ) ^ ((2 : ℕ+) : ℕ)
      norm_num
    have h21 := (isSNClosed_iff.mp hcl).2 ⟨2⟩ h22
    rw [discrete_hpow_mk, Set.singleton_subset_iff] at h21
    change (4 : ℤ) ∣ (2 : ℤ) ^ ((1 : ℕ+) : ℕ) at h21
    norm_num at h21
  have homegaQ : omega Q 2 = 1 :=
    le_antisymm (omega_le_of_isSNClosed (hQ_all 2 1))
      (Subtype.coe_le_coe.mp (Nat.succ_le_of_lt (omega Q 2).pos))
  have homegaP : 2 ≤ omega P 2 := by
    by_contra hlt
    have hlt' : omega P 2 < 2 := not_le.mp hlt
    have hlt2 : (omega P 2 : ℕ) < (2 : ℕ+) := Subtype.coe_lt_coe.mpr hlt'
    have hle1 : omega P 2 ≤ 1 := Subtype.coe_le_coe.mp (Nat.lt_succ_iff.mp hlt2)
    have heq1 : omega P 2 = 1 :=
      le_antisymm hle1 (Subtype.coe_le_coe.mp (Nat.succ_le_of_lt (omega P 2).pos))
    exact hP_not_21 (heq1 ▸ isSNClosed_omega hP_proper 2)
  have hnot : ¬ (omega P 2 ≤ omega Q 2) := by
    rw [homegaQ]
    intro hle
    exact absurd (homegaP.trans hle) (by decide)
  exact ⟨DiscreteMulHyper ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    P, Q, hP_proper, hQ_proper, hsub, hnot⟩

private lemma isSNClosed_mono_right {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {Q : Hyperideal G}
    {s n₁ n₂ : ℕ+} (hn : n₁ ≤ n₂) (h : IsSNClosed Q s n₁) : IsSNClosed Q s n₂ := by
  rw [isSNClosed_iff] at h ⊢
  exact ⟨h.1, fun a ha ↦ hpow_subset_hyperideal_of_le hn (h.2 a ha)⟩

private lemma isSNClosed_mono_left {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {Q : Hyperideal G}
    {s₁ s₂ n : ℕ+} (hs : s₁ ≤ s₂) (h : IsSNClosed Q s₂ n) : IsSNClosed Q s₁ n := by
  rw [isSNClosed_iff] at h ⊢
  exact ⟨h.1, fun a ha ↦ h.2 a (hpow_subset_hyperideal_of_le hs ha)⟩

/-- Sharp repair of Remark 0: inclusion `C(P) ⊆ C(Q)` is antitone in `ω`
(`ω_Q(s) ≤ ω_P(s)`) and monotone in `Ω` (`Ω_P(n) ≤ Ω_Q(n)`). -/
theorem remark0_repaired {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {P Q : Hyperideal G}
    (hP : P.IsProper) (hQ : Q.IsProper) :
    (snClosedSet P ⊆ snClosedSet Q ↔ ∀ s : ℕ+, omega Q s ≤ omega P s) ∧
    (snClosedSet P ⊆ snClosedSet Q ↔ ∀ n : ℕ+, Omega P n ≤ Omega Q n) := by
  constructor
  · constructor
    · intro hsub s
      have hcl : (s, omega P s) ∈ snClosedSet Q :=
        hsub (mem_snClosedSet_iff.mpr (isSNClosed_omega hP s))
      rw [mem_snClosedSet_iff] at hcl
      exact omega_le_of_isSNClosed hcl
    · intro homega ⟨s, n⟩ hsn
      rw [mem_snClosedSet_iff] at hsn ⊢
      exact isSNClosed_mono_right ((homega s).trans (omega_le_of_isSNClosed hsn))
        (isSNClosed_omega hQ s)
  · constructor
    · intro hsub n
      rw [Omega_def]
      refine sSup_le ?_
      rintro _ ⟨s, rfl, hsn⟩
      have hcl : (s, n) ∈ snClosedSet Q := hsub (mem_snClosedSet_iff.mpr hsn)
      rw [mem_snClosedSet_iff] at hcl
      exact coe_le_Omega_of_isSNClosed hcl
    · intro hOmega ⟨s, n⟩ hsn
      rw [mem_snClosedSet_iff] at hsn ⊢
      have hle : (s : ℕ∞) ≤ Omega Q n := (coe_le_Omega_of_isSNClosed hsn).trans (hOmega n)
      by_cases htop : Omega Q n = ⊤
      · obtain ⟨t, hst, ht⟩ := exists_ge_isSNClosed_of_Omega_eq_top htop s
        exact isSNClosed_mono_left hst ht
      · have hlt : Omega Q n < ⊤ := lt_top_iff_ne_top.mpr htop
        obtain ⟨t, ht_eq, ht⟩ := exists_eq_Omega_of_lt_top hQ hlt
        rw [← ht_eq, Nat.cast_le] at hle
        exact isSNClosed_mono_left (Subtype.coe_le_coe.mp hle) ht

/-! ### 5. Theorem 19: Counterexample Without Strong Distributivity and Sharp Repairs -/

private structure FourElemHyper where
  val : ZMod 4
  deriving DecidableEq

private lemma FourElemHyper.ext {a b : FourElemHyper} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

private instance : Zero FourElemHyper := ⟨⟨0⟩⟩
private instance : Add FourElemHyper := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
private instance : Neg FourElemHyper := ⟨fun a ↦ ⟨-a.val⟩⟩
private instance : Sub FourElemHyper := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
private instance : SMul ℕ FourElemHyper := ⟨fun n a ↦ ⟨n • a.val⟩⟩
private instance : SMul ℤ FourElemHyper := ⟨fun n a ↦ ⟨n • a.val⟩⟩

private instance : AddCommGroup FourElemHyper :=
  Function.Injective.addCommGroup FourElemHyper.val
    (fun _ _ h ↦ FourElemHyper.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def fourMulBool (a b z : ZMod 4) : Bool :=
  (z == 0 && (a == 0 || b == 0 || !(a == 2 && b == 2))) ||
    (z == 2 && (a != 0 && b != 0))

private instance : HyperMul FourElemHyper where
  hmul a b := {z | fourMulBool a.val b.val z.val = true}

private lemma fourElem_mem_hmul {a b z : FourElemHyper} :
    z ∈ HyperMul.hmul a b ↔ fourMulBool a.val b.val z.val = true := Iff.rfl

private lemma fourElem_exists_iff {p : FourElemHyper → Prop} :
    (∃ u : FourElemHyper, p u) ↔ ∃ u : ZMod 4, p ⟨u⟩ :=
  ⟨fun ⟨⟨u⟩, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u⟩, hu⟩⟩

private instance : CommMultiplicativeHyperring FourElemHyper where
  hmul_nonempty a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [Set.Nonempty, fourElem_exists_iff]
    simp only [fourElem_mem_hmul]
    revert a b; decide
  hmul_assoc a b c := by
    ext ⟨z⟩
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff]
    simp only [fourElem_exists_iff, fourElem_mem_hmul]
    revert a b c z; decide
  hmul_add_subset a b c := by
    rintro ⟨z⟩ hz
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    change fourMulBool a (b + c) z = true at hz
    change ∃ x : FourElemHyper, x ∈ HyperMul.hmul (⟨a⟩ : FourElemHyper) ⟨b⟩ ∧
      ∃ y : FourElemHyper, y ∈ HyperMul.hmul (⟨a⟩ : FourElemHyper) ⟨c⟩ ∧
      (⟨x.val + y.val⟩ : FourElemHyper) = ⟨z⟩
    simp only [fourElem_exists_iff, fourElem_mem_hmul, FourElemHyper.mk.injEq]
    revert a b c z hz; decide
  add_hmul_subset a b c := by
    rintro ⟨z⟩ hz
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    change fourMulBool (b + c) a z = true at hz
    change ∃ x : FourElemHyper, x ∈ HyperMul.hmul (⟨b⟩ : FourElemHyper) ⟨a⟩ ∧
      ∃ y : FourElemHyper, y ∈ HyperMul.hmul (⟨c⟩ : FourElemHyper) ⟨a⟩ ∧
      (⟨x.val + y.val⟩ : FourElemHyper) = ⟨z⟩
    simp only [fourElem_exists_iff, fourElem_mem_hmul, FourElemHyper.mk.injEq]
    revert a b c z hz; decide
  hmul_neg a b := by
    ext ⟨z⟩
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    simp only [Set.mem_image]
    change fourMulBool a (-b) z = true ↔
      ∃ x : FourElemHyper, x ∈ HyperMul.hmul (⟨a⟩ : FourElemHyper) ⟨b⟩ ∧
        (⟨-x.val⟩ : FourElemHyper) = ⟨z⟩
    simp only [fourElem_exists_iff, fourElem_mem_hmul, FourElemHyper.mk.injEq]
    revert a b z; decide
  neg_hmul a b := by
    ext ⟨z⟩
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    simp only [Set.mem_image]
    change fourMulBool (-a) b z = true ↔
      ∃ x : FourElemHyper, x ∈ HyperMul.hmul (⟨a⟩ : FourElemHyper) ⟨b⟩ ∧
        (⟨-x.val⟩ : FourElemHyper) = ⟨z⟩
    simp only [fourElem_exists_iff, fourElem_mem_hmul, FourElemHyper.mk.injEq]
    revert a b z; decide
  hmul_comm a b := by
    ext ⟨z⟩
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    simp only [fourElem_mem_hmul]
    revert a b z; decide

private instance : HyperringZeroAbsorb FourElemHyper where
  zero_hmul a := by
    ext ⟨z⟩
    rcases a with ⟨a⟩
    rw [fourElem_mem_hmul, Set.mem_singleton_iff, FourElemHyper.mk.injEq]
    change fourMulBool 0 a z = true ↔ z = 0
    revert a z; decide
  hmul_zero a := by
    ext ⟨z⟩
    rcases a with ⟨a⟩
    rw [fourElem_mem_hmul, Set.mem_singleton_iff, FourElemHyper.mk.injEq]
    change fourMulBool a 0 z = true ↔ z = 0
    revert a z; decide

/-- Disproof of Theorem 19 without strong distributivity: in the `4`-element
hyperring on `ZMod 4`, `Q = {0, 2}` is a weakly `(2, 1)`-closed strong `C`-hyperideal that is not
`(2, 1)`-closed, yet `2 ∈ Q` and `2 ∉ nilpotents G`. -/
theorem thm19_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : CommMultiplicativeHyperring G)
    (_ : HyperringZeroAbsorb G)
      (Q : Hyperideal G),
      IsStrongCHyperideal Q ∧ IsWeaklySNClosed Q 2 1 ∧ ¬ IsSNClosed Q 2 1 ∧
      ¬ ((Q : Set G) ⊆ nilpotents G) := by
  let parity : FourElemHyper →+ ZMod 2 :=
    { toFun := fun x ↦ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.val
      map_zero' := rfl
      map_add' := fun x y ↦ map_add (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) x.val y.val }
  have hparity_hmul : ∀ a b z : FourElemHyper, z ∈ HyperMul.hmul a b → parity z = 0 := by
    intro ⟨a⟩ ⟨b⟩ ⟨z⟩ hz
    rw [fourElem_mem_hmul] at hz
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = 0
    revert a b z hz; decide
  let Q : Hyperideal FourElemHyper :=
    { carrier := {x | parity x = 0}
      zero_mem' := map_zero parity
      add_mem' := fun ha hb ↦ by change parity (_ + _) = 0; rw [map_add, ha, hb, add_zero]
      neg_mem' := fun ha ↦ by change parity (-_) = 0; rw [map_neg, ha, neg_zero]
      hmul_mem_left' := fun {r _} _ _ hz ↦ hparity_hmul r _ _ hz
      hmul_mem_right' := fun {r _} _ _ hz ↦ hparity_hmul _ r _ hz }
  have hQ_strong : IsStrongCHyperideal Q := by
    have hlist : ∀ (r : FourElemHyper) (l : List FourElemHyper),
        ∀ u ∈ hmulList₁ r l, ∀ v ∈ hmulList₁ r l, parity u = parity v := by
      intro r l
      cases l with
      | nil =>
        intro u hu v hv
        rw [hmulList₁_nil, Set.mem_singleton_iff] at hu hv
        rw [hu, hv]
      | cons x xs =>
        intro u hu v hv
        rw [hmulList₁_cons, mem_hmulLeft_iff] at hu hv
        rcases hu with ⟨u', _, huu'⟩
        rcases hv with ⟨v', _, hvv'⟩
        rw [hparity_hmul r u' u huu', hparity_hmul r v' v hvv']
    have hterm : ∀ (t : FourElemHyper × List FourElemHyper)
        (ts : List (FourElemHyper × List FourElemHyper)),
        ∀ u ∈ gammaTermSet t ts, ∀ v ∈ gammaTermSet t ts, parity u = parity v := by
      intro t ts
      induction ts generalizing t with
      | nil =>
        rcases t with ⟨r, l⟩
        simpa [gammaTermSet_nil] using hlist r l
      | cons p ps ih =>
        intro u hu v hv
        rcases t with ⟨r, l⟩
        rw [gammaTermSet_cons] at hu hv
        rcases Set.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rcases Set.mem_add.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [map_add, map_add, hlist r l u₁ hu₁ v₁ hv₁, ih p u₂ hu₂ v₂ hv₂]
    rw [isStrongCHyperideal_def]
    rintro t ts ⟨u, huE, huQ⟩ v hvE
    change parity u = 0 at huQ
    change parity v = 0
    rw [← hterm t ts u huE v hvE, huQ]
  have hQ_proper : Q.IsProper := by
    rw [Hyperideal.isProper_iff_exists_not_mem]
    refine ⟨⟨1⟩, ?_⟩
    change parity ⟨1⟩ ≠ 0
    decide
  have hQ_weak : IsWeaklySNClosed Q 2 1 := by
    rw [isWeaklySNClosed_iff]
    refine ⟨hQ_proper, fun x hx0 _ ↦ ?_⟩
    rcases x with ⟨x⟩
    have hcases : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases hcases x with rfl | rfl | rfl | rfl
    · exfalso; apply hx0; rw [hpow_two, fourElem_mem_hmul]; decide
    · exfalso; apply hx0; rw [hpow_two, fourElem_mem_hmul]; decide
    · rw [hpow_one, Set.singleton_subset_iff]
      change parity ⟨2⟩ = 0; decide
    · exfalso; apply hx0; rw [hpow_two, fourElem_mem_hmul]; decide
  have hQ_not : ¬ IsSNClosed Q 2 1 := by
    intro hcl
    have h12 : hpow (⟨1⟩ : FourElemHyper) 2 ⊆ (Q : Set FourElemHyper) := by
      intro z hz
      rw [hpow_two] at hz
      exact hparity_hmul ⟨1⟩ ⟨1⟩ z hz
    have h11 := (isSNClosed_iff.mp hcl).2 ⟨1⟩ h12
    rw [hpow_one, Set.singleton_subset_iff] at h11
    change parity ⟨1⟩ = 0 at h11
    revert h11; decide
  have h2_mem : (⟨2⟩ : FourElemHyper) ∈ Q := by change parity ⟨2⟩ = 0; decide
  have h2_pow : ∀ t : ℕ+, hpow (⟨2⟩ : FourElemHyper) t = {⟨2⟩} := by
    intro t
    induction t using PNat.recOn with
    | one => simp
    | succ t ih =>
      rw [hpow_add_one, ih, hmulRight_singleton]
      ext ⟨z⟩
      rw [fourElem_mem_hmul, Set.mem_singleton_iff, FourElemHyper.mk.injEq]
      change fourMulBool 2 2 z = true ↔ z = 2
      revert z; decide
  have hnot_nil : ¬ ((Q : Set FourElemHyper) ⊆ nilpotents FourElemHyper) := by
    intro hsub
    have h2nil := hsub h2_mem
    rw [mem_nilpotents_iff] at h2nil
    rcases h2nil with ⟨t, ht⟩
    rw [h2_pow t, Set.mem_singleton_iff] at ht
    have h02 : (0 : ZMod 4) = 2 := congrArg FourElemHyper.val ht
    revert h02; decide
  exact ⟨FourElemHyper, inferInstance, inferInstance, inferInstance,
    Q, hQ_strong, hQ_weak, hQ_not, hnot_nil⟩

/-- Sharp repair of Theorem 19: if `nilpotents G` is closed under subtraction,
then any weakly `(s, n)`-closed strong `C`-hyperideal that is not `(s, n)`-closed is contained in
`nilpotents G`. -/
theorem thm19_of_nilpotents_sub_mem {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    {Q : Hyperideal G} {s n : ℕ+}
    (hsub : ∀ u v : G, u ∈ nilpotents G → v ∈ nilpotents G → u - v ∈ nilpotents G)
    (hQ_strong : IsStrongCHyperideal Q) (hQ_weak : IsWeaklySNClosed Q s n)
    (hQ_not : ¬ IsSNClosed Q s n) :
    (Q : Set G) ⊆ nilpotents G := by
  have hweak := isWeaklySNClosed_iff.mp hQ_weak
  have hx_exists : ∃ x : G, hpow x s ⊆ (Q : Set G) ∧ ¬ (hpow x n ⊆ (Q : Set G)) := by
    by_contra hnone
    push Not at hnone
    exact hQ_not (isSNClosed_iff.mpr ⟨hweak.1, hnone⟩)
  rcases hx_exists with ⟨x, hxs, hxn⟩
  have hx0 : (0 : G) ∈ hpow x s := by
    by_contra h0
    exact hxn (hweak.2 x h0 hxs)
  have hx_nil : x ∈ nilpotents G := mem_nilpotents_iff.mpr ⟨s, hx0⟩
  intro a ha
  obtain ⟨t, ts, ⟨e, he⟩, hE_Q, hadd_sub⟩ := hpow_add_subset_add_gammaTermSet ha x s
  have hE_sum_sub : hpow x s + gammaTermSet t ts ⊆ (Q : Set G) := by
    rw [hpow_add_gammaTermSet_eq]
    rw [isStrongCHyperideal_def] at hQ_strong
    refine hQ_strong (x, List.replicate s.natPred x) (t :: ts) ⟨e, ?_, hE_Q he⟩
    rw [← hpow_add_gammaTermSet_eq]
    simpa using Set.add_mem_add hx0 he
  have hxa_s : hpow (x + a) s ⊆ (Q : Set G) := hadd_sub.trans hE_sum_sub
  have hxa0 : (0 : G) ∈ hpow (x + a) s := by
    by_contra h0
    have hxa_n : hpow (x + a) n ⊆ (Q : Set G) := hweak.2 (x + a) h0 hxa_s
    obtain ⟨t', ts', _, hE'_Q, hsub'⟩ := hpow_add_subset_add_gammaTermSet (Q.neg_mem ha) (x + a) n
    have hxn' : hpow x n ⊆ (Q : Set G) := by
      have hxx : x + a + (-a) = x := by abel
      rw [← hxx]
      intro z hz
      rcases Set.mem_add.mp (hsub' hz) with ⟨u, hu, v, hv, rfl⟩
      exact Q.add_mem (hxa_n hu) (hE'_Q hv)
    exact hxn hxn'
  have hxa_nil : x + a ∈ nilpotents G := mem_nilpotents_iff.mpr ⟨s, hxa0⟩
  have ha_eq : x + a - x = a := by abel
  rw [← ha_eq]
  exact hsub (x + a) x hxa_nil hx_nil

private lemma hmulList₁_subsingleton_of_isStrongDistributive {G : Type*}
    [AddCommGroup G] [CommMultiplicativeHyperring G] [IsStrongDistributive G]
    [HyperringZeroAbsorb G]
    (r : G) (l : List G) : (hmulList₁ r l).Subsingleton := by
  induction l generalizing r with
  | nil => rw [hmulList₁_nil]; exact Set.subsingleton_singleton
  | cons x xs ih =>
    intro u hu v hv
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hu hv
    rcases hu with ⟨u', hu', huu'⟩
    rcases hv with ⟨v', hv', hvv'⟩
    rcases ih x hu' hv' with rfl
    exact hmul_subsingleton_of_isStrongDistributive r u' huu' hvv'

private lemma isCHyperideal_bot_of_isStrongDistributive {G : Type*}
    [AddCommGroup G] [CommMultiplicativeHyperring G] [IsStrongDistributive G]
    [HyperringZeroAbsorb G] :
    (⊥ : Hyperideal G).IsCHyperideal := by
  rintro r l ⟨u, huL, huB⟩ v hvL
  rw [hmulList₁_subsingleton_of_isStrongDistributive r l hvL huL]
  exact huB

/-- Sharp repair of Theorem 19 under strong distributivity and zero absorption,
where `nilpotents G = (⊥ : Hyperideal G).primeRadical` is a hyperideal. -/
theorem thm19_of_isStrongDistributive {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] {Q : Hyperideal G} {s n : ℕ+}
    (hQ_strong : IsStrongCHyperideal Q) (hQ_weak : IsWeaklySNClosed Q s n)
    (hQ_not : ¬ IsSNClosed Q s n) :
    (Q : Set G) ⊆ nilpotents G := by
  have hbot_C : (⊥ : Hyperideal G).IsCHyperideal := isCHyperideal_bot_of_isStrongDistributive
  have hnil_iff : ∀ x : G, x ∈ nilpotents G ↔ x ∈ (⊥ : Hyperideal G).primeRadical := by
    intro x
    rw [mem_nilpotents_iff]
    constructor
    · rintro ⟨t, ht⟩
      refine Hyperideal.mem_primeRadical_of_hmulPowSucc_subset (n := t.natPred) ?_
      intro z hz
      rw [← hpow_def] at hz
      rw [hpow_subsingleton_of_isStrongDistributive x t hz ht]
      exact (⊥ : Hyperideal G).zero_mem
    · intro hx
      obtain ⟨m, hm⟩ := (Hyperideal.mem_primeRadical_iff_of_isCHyperideal hbot_C).mp hx
      let t : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      refine ⟨t, ?_⟩
      obtain ⟨y, hy⟩ := hpow_nonempty x t
      have hy0 : y = 0 := by
        rw [hpow_def] at hy
        have hmem := hm hy
        rw [SetLike.mem_coe, Hyperideal.mem_bot] at hmem
        exact hmem
      rwa [← hy0]
  refine thm19_of_nilpotents_sub_mem (fun u v hu hv ↦ ?_) hQ_strong hQ_weak hQ_not
  exact (hnil_iff (u - v)).mpr ((⊥ : Hyperideal G).primeRadical.sub_mem
    ((hnil_iff u).mp hu) ((hnil_iff v).mp hv))

/-! ### 6. Theorem `homo` (1): Non-Proper Pullback Counterexample and Sharp Repair -/

/-- Disproof of Theorem `homo` (1) without properness of the preimage: the
coordinate embedding `ZMod 2 → ZMod 2 × ZMod 2`, `x ↦ (x, 0)` is an injective good homomorphism
and `Q₂ = {(0, 0), (1, 0)}` is weakly `(2, 1)`-closed, yet `Q₂.comap ψ = ⊤` is not proper. -/
theorem thmHomo_left_counterexample :
    ∃ (G₁ G₂ : Type)
      (_ : AddCommGroup G₁) (_ : CommMultiplicativeHyperring G₁) (_ : AddCommGroup G₂)
      (_ : CommMultiplicativeHyperring G₂)
      (_ : HyperringZeroAbsorb G₁) (_ : HyperringZeroAbsorb G₂)
      (_ : One G₁) (_ : IsScalarHyperringIdentity G₁)
      (_ : One G₂) (_ : IsScalarHyperringIdentity G₂)
      (ψ : HyperringGoodHom G₁ G₂) (Q₂ : Hyperideal G₂),
      Function.Injective ψ ∧ IsWeaklySNClosed Q₂ 2 1 ∧ ¬ IsWeaklySNClosed (Q₂.comap ψ) 2 1 := by
  let ψ : HyperringGoodHom (DiscreteMulHyper (ZMod 2))
      (DiscreteMulHyper (ZMod 2 × ZMod 2)) :=
    { toFun := fun x ↦ ⟨(x.val, 0)⟩
      map_zero' := rfl
      map_add' := fun x y ↦ by
        apply DiscreteMulHyper.equiv.symm.injective
        ext <;> simp [DiscreteMulHyper.val_add]
      image_hmul' := fun x y ↦ by
        ext z
        simp only [Set.mem_image, DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, rfl⟩
          apply DiscreteMulHyper.equiv.symm.injective
          ext <;> simp
        · intro hz
          refine ⟨⟨x.val * y.val⟩, rfl, ?_⟩
          rw [hz]
          apply DiscreteMulHyper.equiv.symm.injective
          ext <;> simp }
  let Q₂ : Hyperideal (DiscreteMulHyper (ZMod 2 × ZMod 2)) :=
    { carrier := {p | p.val.2 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by change _ + _ = (0 : ZMod 2); rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by change -_ = (0 : ZMod 2); rw [ha, neg_zero]
      hmul_mem_left' := fun {r _} hp _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        change r.val.2 * _ = (0 : ZMod 2); rw [hp, mul_zero]
      hmul_mem_right' := fun {r _} hp _ hz ↦ by
        rw [DiscreteMulHyper.hmul_mk, Set.mem_singleton_iff] at hz
        rw [hz]
        change _ * r.val.2 = (0 : ZMod 2); rw [hp, zero_mul] }
  have hψ_inj : Function.Injective ψ := fun _ _ hxy ↦
    DiscreteMulHyper.equiv.symm.injective
      (congrArg (fun z : DiscreteMulHyper (ZMod 2 × ZMod 2) ↦ z.val.1) hxy)
  have hQ₂_proper : Q₂.IsProper := by
    rw [Hyperideal.isProper_iff_exists_not_mem]
    refine ⟨⟨(0, 1)⟩, ?_⟩
    intro hmem
    change (1 : ZMod 2) = 0 at hmem
    exact one_ne_zero hmem
  have hQ₂_weak : IsWeaklySNClosed Q₂ 2 1 := by
    rw [isWeaklySNClosed_iff]
    refine ⟨hQ₂_proper, fun p _ hp2 ↦ ?_⟩
    rw [discrete_hpow_mk, Set.singleton_subset_iff] at hp2
    rw [discrete_hpow_mk, Set.singleton_subset_iff]
    change (p.val ^ 2).2 = 0 at hp2
    change (p.val ^ 1).2 = 0
    have h2 : p.val.2 * p.val.2 = 0 := by simpa [pow_two] using hp2
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases p.val.2 with h0 | h1
    · simp [h0]
    · exfalso; rw [h1] at h2; revert h2; decide
  have hnot : ¬ IsWeaklySNClosed (Q₂.comap ψ) 2 1 := by
    intro hcl
    apply (isWeaklySNClosed_iff.mp hcl).1
    rw [eq_top_iff]
    intro x _
    rw [Hyperideal.mem_comap_iff]
    rfl
  exact ⟨DiscreteMulHyper (ZMod 2), DiscreteMulHyper (ZMod 2 × ZMod 2),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ψ, Q₂, hψ_inj, hQ₂_weak, hnot⟩

/-- The pullback `Q₂.comap ψ` along a good homomorphism is proper if and only if the range of `ψ`
is not contained in `Q₂`. -/
lemma isProper_comap_iff_not_range_subset {G₁ G₂ : Type*} [AddCommGroup G₁] [HyperMul G₁]
    [AddCommGroup G₂] [HyperMul G₂] (ψ : HyperringGoodHom G₁ G₂) (Q₂ : Hyperideal G₂) :
    (Q₂.comap ψ).IsProper ↔ ¬ Set.range ψ ⊆ (Q₂ : Set G₂) := by
  rw [Hyperideal.isProper_def, not_iff_not, eq_top_iff]
  constructor
  · rintro h y ⟨x, rfl⟩
    exact Hyperideal.mem_comap_iff.mp (h (Hyperideal.mem_top x))
  · intro h x _
    exact Hyperideal.mem_comap_iff.mpr (h ⟨x, rfl⟩)

/-- Sharp repair of Theorem `homo` (1): if `ψ` is injective, `Q₂` is weakly
`(s, n)`-closed, and `Q₂.comap ψ` is proper (equivalently `¬ Set.range ψ ⊆ Q₂`), then
`Q₂.comap ψ` is weakly `(s, n)`-closed. -/
theorem thmHomo_left_repaired {G₁ G₂ : Type*} [AddCommGroup G₁] [MultiplicativeHyperring G₁]
    [AddCommGroup G₂] [MultiplicativeHyperring G₂] {ψ : HyperringGoodHom G₁ G₂}
    (hψ : Function.Injective ψ)
    {Q₂ : Hyperideal G₂} {s n : ℕ+} (hQ₂ : IsWeaklySNClosed Q₂ s n)
    (hproper : (Q₂.comap ψ).IsProper) :
    IsWeaklySNClosed (Q₂.comap ψ) s n := by
  rw [isWeaklySNClosed_iff]
  refine ⟨hproper, fun a ha0 has ↦ ?_⟩
  have hψ0 : (0 : G₂) ∉ hpow (ψ a) s := by
    intro hmem
    rw [← image_hpow ψ a s] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    have hx0 : x = 0 := hψ (hfx.trans ψ.map_zero.symm)
    exact ha0 (hx0 ▸ hx)
  have hψs : hpow (ψ a) s ⊆ (Q₂ : Set G₂) := by
    rw [← image_hpow ψ a s]
    rintro _ ⟨x, hx, rfl⟩
    exact Hyperideal.mem_comap_iff.mp (has hx)
  have hψn : hpow (ψ a) n ⊆ (Q₂ : Set G₂) := (isWeaklySNClosed_iff.mp hQ₂).2 (ψ a) hψ0 hψs
  intro y hy
  rw [SetLike.mem_coe, Hyperideal.mem_comap_iff]
  apply hψn
  rw [← image_hpow ψ a n]
  exact ⟨y, hy, rfl⟩

end Papers.arxiv_2305_13502
