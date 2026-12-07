module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuheng Su, Zhili Chen, "Secure and
   Scalable Circuit-based Protocol for Multi-Party Private Set Intersection", arXiv:2309.07406,
   https://arxiv.org/abs/2309.07406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2309_07406.Defs
public import Papers.arxiv_2309_07406.KBitonicSort
public import Papers.arxiv_2309_07406.Compare
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Party Sort-Compare-Shuffle (`mSCS`): Stage 3 (Shuffle) and Combined Gate Bound

This module formalizes Section 4.3 (Shuffle), end-to-end composition of plain `mSCS` (Section 4,
Figure 3), and the combined non-free gate upper bound (Section 5.3, L864) of `arXiv:2309.07406`:

* **Distributional privacy of uniform random shuffling (`shuffleDist_eq_of_perm`,
  `shuffleDist_compare_eq_of_inter_eq`, L768–770)**:
  applying a uniformly random permutation `π ∈ S_n` to the `n` outputs of Stage 2 destroys all
  positional information, so the output distribution depends solely on `multiPartyIntersection`.
* **Genuine recursive Beneš oblivious shuffling network (`benesCircuit q σ`, L768–772)**:
  constructed over `Zhegalkin.signature` from `condSwapCircuit σ`, with exact non-free gate count
  `σ * (2 * q - 1) * 2 ^ (q - 1)` (`q ≥ 1`) and full data-independent universality
  (`benesEval_universal`) proved via fixed-point-free involution 2-coloring of `γ`-orbits.
* **End-to-end `mSCS` circuit and combined gate upper bounds (`mscsCircuit`,
  `eval_mscsCircuit`, `mscs_total_andCost_le_paper_bound`,
  `mscs_total_andCost_le_unpadded_bound`, L864)**:
  `cost ≤ σ * ((N_pad / 2) * (log₂ N_pad) ^ 2 + 8 * N_pad / 3 + n_pad)` for arbitrary `m ≥ 2`,
  `n ≥ 1` (`N_pad = 2 ^ p ≥ m * n`, `n_pad = 2 ^ q ≥ n`), yielding
  `σ * (N * (log₂ (2 * N)) ^ 2 + 16 * N / 3 + 2 * n)` purely in unpadded `N = m * n, n`.

## Main definitions

* `Papers.arxiv_2309_07406.shuffleDist`: uniform random permutation distribution on `Fin n → α`.
* `Papers.arxiv_2309_07406.benesSwitches`, `swapLayer`, `benesEval`, `benesCircuit`: recursive
  Beneš oblivious shuffling network and Boolean circuit realization.
* `Papers.arxiv_2309_07406.mscsCircuit`: end-to-end plain `mSCS` Boolean circuit.

## Main results

* `Papers.arxiv_2309_07406.shuffleDist_compare_eq_of_inter_eq`: positional privacy of Stage 3.
* `Papers.arxiv_2309_07406.benesEval_universal`, `eval_benesCircuit`, `andCost_benesCircuit_eq`:
  universality, circuit evaluation agreement, and exact gate count of the Beneš network.
* `Papers.arxiv_2309_07406.mscs_total_andCost_le_paper_bound`,
  `Papers.arxiv_2309_07406.mscs_total_andCost_le_unpadded_bound`: L864 combined gate upper bounds.
-/

public section

namespace Papers.arxiv_2309_07406

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Zhegalkin

/-! ### Uniform Permutation Privacy (Section 4.3, L767–770) -/

/-- Distribution obtained by applying a uniformly random permutation `π ∈ S_n` to an array
`v : Fin n → α` (Section 4.3, L770). -/
noncomputable def shuffleDist {α : Type*} {n : ℕ} (v : Fin n → α) : PMF (Fin n → α) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
    (fun (π : Equiv.Perm (Fin n)) => fun i : Fin n => v (π i))

private theorem exists_perm_of_ofFn_perm {α : Type*} {n : ℕ} {u v : Fin n → α}
    (hperm : (List.ofFn u).Perm (List.ofFn v)) :
    ∃ τ : Equiv.Perm (Fin n), u = v ∘ τ := by
  classical
  have hcard : ∀ x : α,
      (Finset.univ.filter fun i : Fin n => u i = x).card =
      (Finset.univ.filter fun j : Fin n => v j = x).card := fun x => by
    have h1 := count_ofFn_eq_card_filter u x
    have h2 := count_ofFn_eq_card_filter v x
    have h3 := List.perm_iff_count.mp hperm x
    convert h1.symm.trans (h3.trans h2)
  have hfiber (x : α) :
      Nonempty ({i : Fin n // u i = x} ≃ {j : Fin n // v j = x}) := by
    apply Fintype.card_eq.mp
    simpa only [Fintype.card_subtype] using hcard x
  let e : (Σ x : α, {i : Fin n // u i = x}) ≃ (Σ x : α, {j : Fin n // v j = x}) :=
    Equiv.sigmaCongrRight fun x => (hfiber x).some
  let toSig (w : Fin n → α) : Fin n ≃ (Σ x : α, {i : Fin n // w i = x}) :=
    { toFun := fun i => ⟨w i, ⟨i, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, ⟨i, hi⟩⟩ => by subst hi; rfl }
  refine ⟨(toSig u).trans (e.trans (toSig v).symm), ?_⟩
  funext i
  have hprop := ((hfiber (u i)).some ⟨i, rfl⟩).2
  exact hprop.symm

/-- **Permutation invariance of uniform shuffling**: any two arrays that are permutations of each
other produce the exact same distribution under `shuffleDist`. -/
theorem shuffleDist_eq_of_perm {α : Type*} {n : ℕ} {u v : Fin n → α}
    (hperm : (List.ofFn u).Perm (List.ofFn v)) :
    shuffleDist u = shuffleDist v := by
  classical
  obtain ⟨τ, rfl⟩ := exists_perm_of_ofFn_perm hperm
  unfold shuffleDist
  have hcomp : (fun (π : Equiv.Perm (Fin n)) => fun i : Fin n => (v ∘ τ) (π i)) =
      (fun (π : Equiv.Perm (Fin n)) => fun i : Fin n => v (π i)) ∘ (Equiv.mulLeft τ) := by
    funext π i
    rfl
  rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- **Positional privacy of Stage 3 (Shuffle)** (Section 4.3, L768–770):
for any two `m`-party sorted-union inputs with the same intersection (`dummy ∉ I`), the shuffled
Stage-2 output distributions are identical, proving that shuffling destroys all positional
information about parties' input sets. -/
theorem shuffleDist_compare_eq_of_inter_eq {α : Type*} [LinearOrder α] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {sets₁ sets₂ : Fin m → Finset α} {l₁ l₂ : Fin (m * n) → α}
    (h₁ : IsSortedUnion sets₁ l₁) (h₂ : IsSortedUnion sets₂ l₂)
    (hinter : multiPartyIntersection hm sets₁ = multiPartyIntersection hm sets₂)
    {dummy : α} (hdummy : dummy ∉ multiPartyIntersection hm sets₁) :
    shuffleDist (compareMasked hm hn dummy l₁) = shuffleDist (compareMasked hm hn dummy l₂) := by
  apply shuffleDist_eq_of_perm
  rw [List.perm_iff_count]
  intro x
  have hc1 := compareMasked_count_eq hm hn h₁ hdummy
  have hc2 := compareMasked_count_eq hm hn h₂ (hinter ▸ hdummy)
  by_cases hxd : x = dummy
  · subst hxd
    rw [hc1.2, hc2.2, hinter]
  · rw [hc1.1 x hxd, hc2.1 x hxd, hinter]

/-! ### Recursive Beneš Oblivious Shuffling Network (Section 4.3, L768–772) -/

/-- Number of `2`-input conditional-swap switches in a recursive Beneš network on `2 ^ q` elements:
`0` for `q = 0`, `1` for `q = 1`, and `(2 * q - 1) * 2 ^ (q - 1)` for `q ≥ 1`. -/
def benesSwitches : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | q + 2 => 2 ^ (q + 1) + (benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1)

/-- Closed-form switch count of the Beneš network on `2 ^ q` items (`q ≥ 1`):
`benesSwitches q = (2 * q - 1) * 2 ^ (q - 1)`. -/
theorem benesSwitches_eq {q : ℕ} (hq : 1 ≤ q) :
    benesSwitches q = (2 * q - 1) * 2 ^ (q - 1) := by
  cases q with
  | zero => omega
  | succ q' =>
    induction q' with
    | zero => simp [benesSwitches]
    | succ q'' ih =>
      simp only [benesSwitches, Nat.add_sub_cancel] at ih ⊢
      rw [ih (by omega), Nat.pow_succ]
      have h1 : 2 * (q'' + 1) - 1 = 2 * q'' + 1 := by omega
      have h2 : 2 * (q'' + 1 + 1) - 1 = 2 * q'' + 3 := by omega
      rw [h1, h2]
      ring

/-- Upper bound `benesSwitches q ≤ q * 2 ^ q` valid for all `q : ℕ`. -/
theorem benesSwitches_le (q : ℕ) : benesSwitches q ≤ q * 2 ^ q := by
  cases q with
  | zero => simp [benesSwitches]
  | succ q' =>
    rw [benesSwitches_eq (by omega), Nat.add_sub_cancel, Nat.pow_succ]
    have hsub : 2 * (q' + 1) - 1 ≤ 2 * (q' + 1) := Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_right (2 ^ q') hsub
    linarith

private theorem finProdFinEquiv_val' {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Single layer of `2 ^ q` disjoint adjacent conditional swaps on `2 ^ (q + 1)` elements. -/
def swapLayer {α : Type*} {q : ℕ} (s : BitString (2 ^ q)) (v : Fin (2 ^ (q + 1)) → α) :
    Fin (2 ^ (q + 1)) → α := fun idx =>
  let ir := finProdFinEquiv.symm idx
  let r' : Fin 2 := if s ir.1 then if ir.2 = 0 then 1 else 0 else ir.2
  v (finProdFinEquiv (ir.1, r'))

/-- Functional evaluation of the recursive Beneš oblivious shuffling network on `2 ^ q` items. -/
def benesEval {α : Type*} : (q : ℕ) → BitString (benesSwitches q) →
    (Fin (2 ^ q) → α) → Fin (2 ^ q) → α
  | 0, _, v => v
  | 1, ctrl, v => swapLayer ctrl v
  | q + 2, ctrl, v =>
    let h := 2 ^ (q + 1)
    let sw := benesSwitches (q + 1)
    let cIn : BitString h := fun i =>
      ctrl (Fin.castAdd h (Fin.castAdd (sw + sw) i))
    let cUp : BitString sw := fun i =>
      ctrl (Fin.castAdd h (Fin.natAdd h (Fin.castAdd sw i)))
    let cLo : BitString sw := fun i =>
      ctrl (Fin.castAdd h (Fin.natAdd h (Fin.natAdd sw i)))
    let cOut : BitString h := fun i =>
      ctrl (Fin.natAdd (h + (sw + sw)) i)
    let v1 := swapLayer cIn v
    let u := benesEval (q + 1) cUp (evenHalf v1)
    let w := benesEval (q + 1) cLo (oddHalf v1)
    swapLayer cOut (interleave fun i => (u i, w i))

/-- Fixed-point-free involution 2-coloring theorem (core combinatorial engine of Beneš routing):
for any two fixed-point-free involutions `α, β` on a finite linearly ordered type `V`, there exists
a 2-coloring `c : V → Bool` reversing color under both `α` and `β`. -/
private theorem exists_two_coloring_of_involutions {V : Type*} [Finite V] [LinearOrder V]
    (α β : Equiv.Perm V)
    (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v)
    (hαf : ∀ v, α v ≠ v) (hβf : ∀ v, β v ≠ v) :
    ∃ c : V → Bool, (∀ v, c (α v) = !c v) ∧ (∀ v, c (β v) = !c v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let γ : Equiv.Perm V := β * α
  have hα_inv : α⁻¹ = α := by
    ext v; exact α.symm_apply_eq.mpr (hα v).symm
  have hβ_inv : β⁻¹ = β := by
    ext v; exact β.symm_apply_eq.mpr (hβ v).symm
  have hconj : ∀ m : ℤ, ∀ v : V, α ((γ ^ m) v) = (γ ^ (-m)) (α v) := by
    have hstep1 : ∀ v : V, α (γ v) = γ⁻¹ (α v) := fun v => by
      simp [γ, Equiv.Perm.mul_apply, hα_inv, hβ_inv]
    have hstepm1 : ∀ v : V, α (γ⁻¹ v) = γ (α v) := fun v => by
      simp [γ, Equiv.Perm.mul_apply, hα_inv, hβ_inv, hα]
    intro m
    induction m using Int.induction_on with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih (γ v), hstep1 v, ← Equiv.Perm.mul_apply,
        ← zpow_neg_one, ← zpow_add]
      congr 2; ring
    | pred k ih =>
      intro v
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (γ⁻¹ v), hstepm1 v, ← Equiv.Perm.mul_apply,
        ← zpow_add_one]
      congr 2; ring
  have hdisj : ∀ (v : V) (m : ℤ), (γ ^ m) v ≠ α v := by
    intro v m hm
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 := congrArg (γ ^ (-r)) hm
      rw [← Equiv.Perm.mul_apply, ← zpow_add, ← hconj r v] at h1
      have hsimp : -r + (r + r) = r := by ring
      rw [hsimp] at h1
      exact hαf ((γ ^ r) v) h1.symm
    · have h1 := congrArg (γ ^ (-r)) hm
      rw [← Equiv.Perm.mul_apply, ← zpow_add, ← hconj r v] at h1
      have hsimp : -r + (2 * r + 1) = 1 + r := by ring
      rw [hsimp, zpow_add, zpow_one, Equiv.Perm.mul_apply] at h1
      exact hβf (α ((γ ^ r) v)) h1
  let orb (v : V) : Finset V := Finset.univ.filter fun w : V => ∃ m : ℤ, (γ ^ m) v = w
  have horb_ne (v : V) : (orb v).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  have horb_eq : ∀ v w : V, (∃ m : ℤ, (γ ^ m) v = w) → orb v = orb w := by
    rintro v w ⟨m, rfl⟩
    ext u
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k - m, by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k + m, by rw [← Equiv.Perm.mul_apply, ← zpow_add]⟩
  let mu (v : V) : V := (orb v).min' (horb_ne v)
  have hmu_ne : ∀ v : V, mu v ≠ mu (α v) := by
    intro v heq
    have hm1 : mu v ∈ orb v := (orb v).min'_mem (horb_ne v)
    have hm2 : mu v ∈ orb (α v) := heq ▸ (orb (α v)).min'_mem (horb_ne (α v))
    obtain ⟨m1, hm1⟩ := (Finset.mem_filter.mp hm1).2
    obtain ⟨m2, hm2⟩ := (Finset.mem_filter.mp hm2).2
    have hcontra : (γ ^ (m1 - m2)) v = α v := by
      have := congrArg (γ ^ (-m2)) (hm1.trans hm2.symm)
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at this
      simpa [sub_eq_add_neg, add_comm] using this
    exact hdisj v (m1 - m2) hcontra
  refine ⟨fun v => decide (mu v < mu (α v)), fun v => ?_, fun v => ?_⟩
  · dsimp only
    rw [hα v]
    rcases lt_or_gt_of_ne (hmu_ne v) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  · dsimp only
    have hβ1 : orb (β v) = orb (α v) :=
      (horb_eq (α v) (β v) ⟨1, by simp [γ, Equiv.Perm.mul_apply, hα]⟩).symm
    have hβ2 : orb (α (β v)) = orb v :=
      (horb_eq v (α (β v)) ⟨-1, by simp [γ, Equiv.Perm.mul_apply, hα_inv, hβ_inv]⟩).symm
    have hmu1 : mu (β v) = mu (α v) := by simp only [mu, hβ1]
    have hmu2 : mu (α (β v)) = mu v := by simp only [mu, hβ2]
    rw [hmu1, hmu2]
    rcases lt_or_gt_of_ne (hmu_ne v) with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]

/-- **Universality of the Beneš oblivious shuffling network** (Section 4.3, L770):
for every `q : ℕ` and every permutation `π ∈ S_{2^q}`, there exists a data-independent control-bit
assignment `ctrl : BitString (benesSwitches q)` such that `benesEval q ctrl v = v ∘ π` for all
element types `α` and input arrays `v : Fin (2 ^ q) → α`. -/
theorem benesEval_universal :
    ∀ (q : ℕ) (π : Equiv.Perm (Fin (2 ^ q))),
      ∃ ctrl : BitString (benesSwitches q),
        ∀ {α : Type*} (v : Fin (2 ^ q) → α), benesEval q ctrl v = v ∘ π
  | 0, π =>
    ⟨fun i => i.elim0, fun v => by
      funext i
      have h : π i = i := Fin.ext (by have := (π i).isLt; have := i.isLt; omega)
      simp [benesEval, h]⟩
  | 1, π => by
    let e1 : Fin 1 × Fin 2 ≃ Fin (2 ^ 1) := finProdFinEquiv
    let b : Bool := decide (π (e1 (0, 0)) ≠ e1 (0, 0))
    refine ⟨fun _ => b, fun v => ?_⟩
    funext idx
    obtain ⟨⟨i, r⟩, rfl⟩ := e1.surjective idx
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have hswap : swapLayer (fun _ : Fin (2 ^ 0) => b) v (e1 (0, r)) =
        v (e1 (0, if b then if r = 0 then 1 else 0 else r)) := by
      change v (finProdFinEquiv ((e1.symm (e1 (0, r))).1,
        if b then if (e1.symm (e1 (0, r))).2 = 0 then 1 else 0 else (e1.symm (e1 (0, r))).2)) = _
      rw [e1.symm_apply_apply]
    change swapLayer (fun _ : Fin (2 ^ 0) => b) v (e1 (0, r)) = v (π (e1 (0, r)))
    rw [hswap]
    have h0ne1 : e1 (0, 0) ≠ e1 (0, 1) := fun h => by
      have := congrArg Prod.snd (e1.injective h); cases this
    have hcases : ∀ x : Fin (2 ^ 1), x = e1 (0, 0) ∨ x = e1 (0, 1) := fun x => by
      obtain ⟨⟨j, s⟩, rfl⟩ := e1.surjective x
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      fin_cases s <;> simp
    fin_cases r
    · rcases hcases (π (e1 (0, 0))) with h0 | h1
      · simp [b, h0]
      · simp [b, h1, h0ne1.symm]
    · rcases hcases (π (e1 (0, 0))) with h0 | h1
      · rcases hcases (π (e1 (0, 1))) with h10 | h11
        · exact False.elim (h0ne1 (π.injective (h0.trans h10.symm)))
        · simp [b, h0, h11]
      · rcases hcases (π (e1 (0, 1))) with h10 | h11
        · simp [b, h1, h10, h0ne1.symm]
        · exact False.elim (h0ne1 (π.injective (h1.trans h11.symm)))
  | q + 2, π => by
    let h := 2 ^ (q + 1)
    let e : Fin h × Fin 2 ≃ Fin (2 ^ (q + 2)) := finProdFinEquiv
    let flipPair : Equiv.Perm (Fin (2 ^ (q + 2))) :=
      e.symm.trans (((Equiv.refl (Fin h)).prodCongr (Equiv.swap (0 : Fin 2) 1)).trans e)
    have hflip_apply : ∀ (i : Fin h) (r : Fin 2),
        flipPair (e (i, r)) = e (i, if r = 0 then 1 else 0) := by
      intro i r
      change e ((Equiv.refl (Fin h)).prodCongr (Equiv.swap (0 : Fin 2) 1) (e.symm (e (i, r)))) = _
      rw [e.symm_apply_apply]
      fin_cases r <;> rfl
    have hflip_inv : ∀ u : Fin (2 ^ (q + 2)), flipPair (flipPair u) = u := by
      intro u
      obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective u
      rw [hflip_apply, hflip_apply]
      fin_cases r <;> rfl
    have hflip_ne : ∀ u : Fin (2 ^ (q + 2)), flipPair u ≠ u := by
      intro u heq
      obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective u
      rw [hflip_apply] at heq
      have hr := congrArg Prod.snd (e.injective heq)
      fin_cases r <;> cases hr
    let β : Equiv.Perm (Fin (2 ^ (q + 2))) := π.symm.trans (flipPair.trans π)
    have hβ_inv : ∀ u, β (β u) = u := fun u => by simp [β, hflip_inv]
    have hβ_ne : ∀ u, β u ≠ u := fun u heq => by
      have := congrArg π.symm heq
      simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply] at this
      exact hflip_ne (π.symm u) this
    obtain ⟨c, hc_in, hc_out⟩ :=
      exists_two_coloring_of_involutions flipPair β hflip_inv hβ_inv hflip_ne hβ_ne
    let cIn : BitString h := fun i => c (e (i, (0 : Fin 2)))
    let cOut : BitString h := fun j => c (π (e (j, (0 : Fin 2))))
    let inPerm : Equiv.Perm (Fin (2 ^ (q + 2))) :=
      { toFun := fun idx =>
          let ir := e.symm idx
          e (ir.1, if cIn ir.1 then if ir.2 = 0 then 1 else 0 else ir.2)
        invFun := fun idx =>
          let ir := e.symm idx
          e (ir.1, if cIn ir.1 then if ir.2 = 0 then 1 else 0 else ir.2)
        left_inv := fun idx => by
          obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective idx
          dsimp only
          rw [e.symm_apply_apply, e.symm_apply_apply]
          cases cIn i <;> fin_cases r <;> rfl
        right_inv := fun idx => by
          obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective idx
          dsimp only
          rw [e.symm_apply_apply, e.symm_apply_apply]
          cases cIn i <;> fin_cases r <;> rfl }
    let outPerm : Equiv.Perm (Fin (2 ^ (q + 2))) :=
      { toFun := fun idx =>
          let jr := e.symm idx
          e (jr.1, if cOut jr.1 then if jr.2 = 0 then 1 else 0 else jr.2)
        invFun := fun idx =>
          let jr := e.symm idx
          e (jr.1, if cOut jr.1 then if jr.2 = 0 then 1 else 0 else jr.2)
        left_inv := fun idx => by
          obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective idx
          dsimp only
          rw [e.symm_apply_apply, e.symm_apply_apply]
          cases cOut j <;> fin_cases r <;> rfl
        right_inv := fun idx => by
          obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective idx
          dsimp only
          rw [e.symm_apply_apply, e.symm_apply_apply]
          cases cOut j <;> fin_cases r <;> rfl }
    have hin_apply : ∀ (i : Fin h) (r : Fin 2),
        inPerm (e (i, r)) = e (i, if cIn i then if r = 0 then 1 else 0 else r) := by
      intro i r
      change e ((e.symm (e (i, r))).1,
        if cIn (e.symm (e (i, r))).1 then if (e.symm (e (i, r))).2 = 0 then 1 else 0
        else (e.symm (e (i, r))).2) = _
      rw [e.symm_apply_apply]
    have hout_apply : ∀ (j : Fin h) (r : Fin 2),
        outPerm (e (j, r)) = e (j, if cOut j then if r = 0 then 1 else 0 else r) := by
      intro j r
      change e ((e.symm (e (j, r))).1,
        if cOut (e.symm (e (j, r))).1 then if (e.symm (e (j, r))).2 = 0 then 1 else 0
        else (e.symm (e (j, r))).2) = _
      rw [e.symm_apply_apply]
    have hc_inPerm : ∀ (i : Fin h) (r : Fin 2),
        c (inPerm (e (i, r))) = decide (r = 1) := by
      intro i r
      rw [hin_apply]
      have hc1 : c (e (i, (1 : Fin 2))) = !c (e (i, (0 : Fin 2))) := by
        have := hc_in (e (i, (0 : Fin 2)))
        rwa [hflip_apply] at this
      fin_cases r <;> cases h0 : c (e (i, (0 : Fin 2))) <;> simp [cIn, h0, hc1]
    have hc_outPerm : ∀ (j : Fin h) (r : Fin 2),
        c (π (outPerm (e (j, r)))) = decide (r = 1) := by
      intro j r
      rw [hout_apply]
      have hc1 : c (π (e (j, (1 : Fin 2)))) = !c (π (e (j, (0 : Fin 2)))) := by
        have := hc_out (π (e (j, (0 : Fin 2))))
        simp only [β, Equiv.trans_apply, Equiv.symm_apply_apply] at this
        rwa [hflip_apply] at this
      fin_cases r <;> cases h0 : c (π (e (j, (0 : Fin 2)))) <;> simp [cOut, h0, hc1]
    let midPerm : Equiv.Perm (Fin (2 ^ (q + 2))) :=
      outPerm.trans (π.trans inPerm.symm)
    have hmid_parity : ∀ (j : Fin h) (r : Fin 2),
        (e.symm (midPerm (e (j, r)))).2 = r := by
      intro j r
      generalize hp_def : e.symm (midPerm (e (j, r))) = p
      rcases p with ⟨p1, p2⟩
      have hp : e (p1, p2) = midPerm (e (j, r)) := by
        rw [← hp_def, e.apply_symm_apply]
      have heq1 : inPerm (e (p1, p2)) = π (outPerm (e (j, r))) := by
        rw [hp]
        simp [midPerm]
      have hcol := congrArg c heq1
      rw [hc_inPerm p1 p2, hc_outPerm j r] at hcol
      fin_cases p2 <;> fin_cases r <;> simp at hcol ⊢
    let πUp : Equiv.Perm (Fin h) :=
      Equiv.ofBijective
        (fun j => (e.symm (midPerm (e (j, (0 : Fin 2))))).1)
        (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨fun j₁ j₂ heq => by
          have hpair : e.symm (midPerm (e (j₁, (0 : Fin 2)))) =
              e.symm (midPerm (e (j₂, (0 : Fin 2)))) :=
            Prod.ext heq ((hmid_parity j₁ 0).trans (hmid_parity j₂ 0).symm)
          exact congrArg Prod.fst (e.injective (midPerm.injective (e.symm.injective hpair))), rfl⟩)
    let πLo : Equiv.Perm (Fin h) :=
      Equiv.ofBijective
        (fun j => (e.symm (midPerm (e (j, (1 : Fin 2))))).1)
        (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨fun j₁ j₂ heq => by
          have hpair : e.symm (midPerm (e (j₁, (1 : Fin 2)))) =
              e.symm (midPerm (e (j₂, (1 : Fin 2)))) :=
            Prod.ext heq ((hmid_parity j₁ 1).trans (hmid_parity j₂ 1).symm)
          exact congrArg Prod.fst (e.injective (midPerm.injective (e.symm.injective hpair))), rfl⟩)
    obtain ⟨cUp, hcUp⟩ := benesEval_universal (q + 1) πUp
    obtain ⟨cLo, hcLo⟩ := benesEval_universal (q + 1) πLo
    let ctrl : BitString (benesSwitches (q + 2)) :=
      Fin.append (Fin.append cIn (Fin.append cUp cLo)) cOut
    refine ⟨ctrl, fun {α} v => ?_⟩
    have hIn : (fun i : Fin (2 ^ (q + 1)) => ctrl (Fin.castAdd (2 ^ (q + 1)) (Fin.castAdd
        (benesSwitches (q + 1) + benesSwitches (q + 1)) i))) = cIn := by
      funext i
      change Fin.append (Fin.append cIn (Fin.append cUp cLo)) cOut
        (Fin.castAdd h (Fin.castAdd (benesSwitches (q + 1) + benesSwitches (q + 1)) i)) = cIn i
      rw [Fin.append_left, Fin.append_left]
    have hUp : (fun i : Fin (benesSwitches (q + 1)) => ctrl (Fin.castAdd (2 ^ (q + 1))
        (Fin.natAdd (2 ^ (q + 1)) (Fin.castAdd (benesSwitches (q + 1)) i)))) = cUp := by
      funext i
      change Fin.append (Fin.append cIn (Fin.append cUp cLo)) cOut
        (Fin.castAdd h (Fin.natAdd h (Fin.castAdd (benesSwitches (q + 1)) i))) = cUp i
      rw [Fin.append_left, Fin.append_right, Fin.append_left]
    have hLo : (fun i : Fin (benesSwitches (q + 1)) => ctrl (Fin.castAdd (2 ^ (q + 1))
        (Fin.natAdd (2 ^ (q + 1)) (Fin.natAdd (benesSwitches (q + 1)) i)))) = cLo := by
      funext i
      change Fin.append (Fin.append cIn (Fin.append cUp cLo)) cOut
        (Fin.castAdd h (Fin.natAdd h (Fin.natAdd (benesSwitches (q + 1)) i))) = cLo i
      rw [Fin.append_left, Fin.append_right, Fin.append_right]
    have hOut : (fun i : Fin (2 ^ (q + 1)) => ctrl (Fin.natAdd (2 ^ (q + 1) +
        (benesSwitches (q + 1) + benesSwitches (q + 1))) i)) = cOut := by
      funext i
      change Fin.append (Fin.append cIn (Fin.append cUp cLo)) cOut
        (Fin.natAdd (h + (benesSwitches (q + 1) + benesSwitches (q + 1))) i) = cOut i
      rw [Fin.append_right]
    funext idx
    obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective idx
    have hswap_e : ∀ (s : BitString h) (w : Fin (2 ^ (q + 2)) → α) (i : Fin h) (b : Fin 2),
        swapLayer s w (e (i, b)) = w (e (i, if s i then if b = 0 then 1 else 0 else b)) := by
      intro s w i b
      change w (finProdFinEquiv ((e.symm (e (i, b))).1,
        if s (e.symm (e (i, b))).1 then if (e.symm (e (i, b))).2 = 0 then 1 else 0
        else (e.symm (e (i, b))).2)) = _
      rw [e.symm_apply_apply]; rfl
    have hinter_e : ∀ (f : Fin h → α × α) (i : Fin h) (b : Fin 2),
        interleave f (e (i, b)) = if b = 0 then (f i).1 else (f i).2 := fun f i b =>
      interleave_pair f i b
    rw [benesEval]
    rw [hIn, hUp, hLo, hOut, hcUp, hcLo, hswap_e, hinter_e]
    set r' : Fin 2 := if cOut j then if r = 0 then 1 else 0 else r
    have hr'_cases : r' = 0 ∨ r' = 1 := by
      fin_cases r <;> cases hc : cOut j <;> simp [r', hc]
    have hout_inv : outPerm (e (j, r')) = e (j, r) := by
      rw [hout_apply]
      fin_cases r <;> cases hc : cOut j <;> simp [r', hc]
    have hmid_eq : midPerm (e (j, r')) = e (if r' = 0 then πUp j else πLo j, r') := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      refine Prod.ext ?_ (hmid_parity j r')
      rcases hr'_cases with hr' | hr'
      · rw [hr']; rfl
      · rw [hr']; rfl
    have hpi_eq : π (e (j, r)) = inPerm (e (if r' = 0 then πUp j else πLo j, r')) := by
      have h1 : inPerm (midPerm (e (j, r'))) = π (outPerm (e (j, r'))) := by simp [midPerm]
      rw [hout_inv, hmid_eq] at h1
      exact h1.symm
    change (if r' = 0 then (evenHalf (swapLayer cIn v)) (πUp j)
      else (oddHalf (swapLayer cIn v)) (πLo j)) = v (π (e (j, r)))
    rw [hpi_eq, hin_apply]
    rcases hr'_cases with hr' | hr'
    · rw [hr']
      simp only [↓reduceIte, evenHalf_eq_at]
      exact hswap_e cIn v (πUp j) 0
    · rw [hr']
      simp only [Fin.reduceEq, ↓reduceIte, oddHalf_eq_at]
      exact hswap_e cIn v (πLo j) 1

/-! ### Beneš Boolean Circuit Realization -/

private def benesLayerGather (h σ : ℕ) :
    Fin (h * (1 + (σ + σ))) → Fin (h + h * (σ + σ)) := fun idx =>
  let ip := finProdFinEquiv.symm idx
  Fin.addCases (fun _ => Fin.castAdd (h * (σ + σ)) ip.1)
    (fun b => Fin.natAdd h (finProdFinEquiv (ip.1, b))) ip.2

/-- Layer of `h` parallel `σ`-bit conditional swaps over `Zhegalkin.signature`: takes `h` control
bits and `h * (σ + σ)` data bits (`h` pairs of `σ`-bit records) and uses `σ * h` AND gates. -/
def swapLayerCircuit (h σ : ℕ) :
    Circuit Zhegalkin.signature (h + h * (σ + σ)) (h * (σ + σ)) :=
  ((condSwapCircuit σ).replicate h).comp (Circuit.wiring Zhegalkin.signature (benesLayerGather h σ))

/-- Exact non-free gate count of `swapLayerCircuit h σ`: `σ * h`. -/
@[simp]
theorem andCost_swapLayerCircuit (h σ : ℕ) :
    (swapLayerCircuit h σ).program.cost andCost = σ * h := by
  simp only [swapLayerCircuit, Circuit.cost_program_comp, Circuit.cost_program_replicate,
    Circuit.cost_program_wiring, andCost_condSwapCircuit, zero_add, Nat.mul_comm]

private theorem eval_swapLayerCircuit (q σ : ℕ) (s : BitString (2 ^ q))
    (v : Fin (2 ^ (q + 1)) → BitString σ) :
    let packPairs (u : Fin (2 ^ (q + 1)) → BitString σ) : BitString (2 ^ q * (σ + σ)) :=
      BitString.blocksEquiv.symm fun i => Fin.append (evenHalf u i) (oddHalf u i)
    (swapLayerCircuit (2 ^ q) σ).eval Zhegalkin.interpretation (Fin.append s (packPairs v)) =
      packPairs (swapLayer s v) := by
  intro packPairs
  have hblk : ∀ i : Fin (2 ^ q),
      BitString.block (Fin.append s (packPairs v) ∘ benesLayerGather (2 ^ q) σ) i =
        Fin.append ![s i] (Fin.append (evenHalf v i) (oddHalf v i)) := by
    intro i
    funext k
    cases k using Fin.addCases with
    | left k0 =>
      fin_cases k0
      simp only [BitString.block_apply, Function.comp_apply, benesLayerGather, Fin.addCases_left,
        Equiv.symm_apply_apply, Fin.append_left]
      rfl
    | right kb =>
      simp only [BitString.block_apply, Function.comp_apply, benesLayerGather, Fin.addCases_right,
        Equiv.symm_apply_apply, Fin.append_right, packPairs, BitString.blocksEquiv_symm_apply]
  funext idx
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [swapLayerCircuit, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_replicate_apply, hblk, eval_condSwapCircuit, packPairs,
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  cases hs : s i <;> cases b using Fin.addCases with
  | left b =>
    simp only [Fin.append_left, evenHalf_eq_at, oddHalf_eq_at, swapLayer, Equiv.symm_apply_apply,
      hs, Bool.false_eq_true, ↓reduceIte]
  | right b =>
    simp only [Fin.append_right, evenHalf_eq_at, oddHalf_eq_at, swapLayer, Equiv.symm_apply_apply,
      hs, Bool.false_eq_true, Fin.reduceEq, ↓reduceIte]

private def benesPackPairsWire (q σ : ℕ) :
    Fin (2 ^ q * (σ + σ)) → Fin (2 ^ (q + 1) * σ) := fun idx =>
  let ib := finProdFinEquiv.symm idx
  Fin.addCases (fun b => finProdFinEquiv (finProdFinEquiv (ib.1, (0 : Fin 2)), b))
    (fun b => finProdFinEquiv (finProdFinEquiv (ib.1, (1 : Fin 2)), b)) ib.2

private def benesUnpackPairsWire (q σ : ℕ) :
    Fin (2 ^ (q + 1) * σ) → Fin (2 ^ q * (σ + σ)) := fun idx =>
  let jb := finProdFinEquiv.symm idx
  let ir := finProdFinEquiv.symm jb.1
  if ir.2 = 0 then finProdFinEquiv (ir.1, Fin.castAdd σ jb.2)
  else finProdFinEquiv (ir.1, Fin.natAdd σ jb.2)

private def benesSplitRecWire (q σ : ℕ) :
    Fin ((benesSwitches (q + 1) + 2 ^ (q + 1) * σ) +
         (benesSwitches (q + 1) + 2 ^ (q + 1) * σ) + 2 ^ (q + 1)) →
    Fin (2 ^ (q + 1) * (σ + σ) +
         ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1))) :=
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (fun c => Fin.natAdd (2 ^ (q + 1) * (σ + σ))
          (Fin.castAdd (2 ^ (q + 1)) (Fin.castAdd (benesSwitches (q + 1)) c)))
        (fun idx =>
          let ib := finProdFinEquiv.symm idx
          Fin.castAdd ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1))
            (finProdFinEquiv (ib.1, Fin.castAdd σ ib.2))))
      (Fin.addCases
        (fun c => Fin.natAdd (2 ^ (q + 1) * (σ + σ))
          (Fin.castAdd (2 ^ (q + 1)) (Fin.natAdd (benesSwitches (q + 1)) c)))
        (fun idx =>
          let ib := finProdFinEquiv.symm idx
          Fin.castAdd ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1))
            (finProdFinEquiv (ib.1, Fin.natAdd σ ib.2)))))
    (fun c => Fin.natAdd (2 ^ (q + 1) * (σ + σ))
      (Fin.natAdd (benesSwitches (q + 1) + benesSwitches (q + 1)) c))

private def benesOutGatherWire (q σ : ℕ) :
    Fin (2 ^ (q + 1) + 2 ^ (q + 1) * (σ + σ)) →
    Fin ((2 ^ (q + 1) * σ + 2 ^ (q + 1) * σ) + 2 ^ (q + 1)) :=
  Fin.addCases
    (fun c => Fin.natAdd (2 ^ (q + 1) * σ + 2 ^ (q + 1) * σ) c)
    (fun idx =>
      let ib := finProdFinEquiv.symm idx
      Fin.addCases
        (fun b => Fin.castAdd (2 ^ (q + 1))
          (Fin.castAdd (2 ^ (q + 1) * σ) (finProdFinEquiv (ib.1, b))))
        (fun b => Fin.castAdd (2 ^ (q + 1))
          (Fin.natAdd (2 ^ (q + 1) * σ) (finProdFinEquiv (ib.1, b)))) ib.2)

private def benesInGatherWire (q σ : ℕ) :
    Fin ((2 ^ (q + 1) + 2 ^ (q + 1) * (σ + σ)) +
         ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1))) →
    Fin (benesSwitches (q + 2) + 2 ^ (q + 2) * σ) :=
  Fin.addCases
    (Fin.addCases
      (fun c => Fin.castAdd (2 ^ (q + 2) * σ)
        (Fin.castAdd (2 ^ (q + 1)) (Fin.castAdd (benesSwitches (q + 1) + benesSwitches (q + 1)) c)))
      (fun idx => Fin.natAdd (benesSwitches (q + 2)) (benesPackPairsWire (q + 1) σ idx)))
    (Fin.addCases
      (fun c => Fin.castAdd (2 ^ (q + 2) * σ)
        (Fin.castAdd (2 ^ (q + 1)) (Fin.natAdd (2 ^ (q + 1)) c)))
      (fun c => Fin.castAdd (2 ^ (q + 2) * σ)
        (Fin.natAdd (2 ^ (q + 1) + (benesSwitches (q + 1) + benesSwitches (q + 1))) c)))

private def benesGather1 (σ : ℕ) :
    Fin (2 ^ 0 + 2 ^ 0 * (σ + σ)) → Fin (benesSwitches 1 + 2 ^ 1 * σ) :=
  Fin.addCases (fun c => Fin.castAdd (2 ^ 1 * σ) c)
    (fun idx => Fin.natAdd (benesSwitches 1) (benesPackPairsWire 0 σ idx))

/-- **Genuine Beneš oblivious shuffling network circuit** over `Zhegalkin.signature` on `2 ^ q`
elements of `σ` bits (Section 4.3, L768–772), built recursively from `condSwapCircuit σ`. -/
def benesCircuit : (q σ : ℕ) →
    Circuit Zhegalkin.signature (benesSwitches q + 2 ^ q * σ) (2 ^ q * σ)
  | 0, _ => Circuit.wiring Zhegalkin.signature (Fin.natAdd 0)
  | 1, σ =>
    (Circuit.wiring Zhegalkin.signature (benesUnpackPairsWire 0 σ)).comp
      ((swapLayerCircuit (2 ^ 0) σ).comp (Circuit.wiring Zhegalkin.signature (benesGather1 σ)))
  | q + 2, σ =>
    let stage1 :=
      ((swapLayerCircuit (2 ^ (q + 1)) σ).parallel
        (Circuit.id Zhegalkin.signature
          ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1)))).comp
        (Circuit.wiring Zhegalkin.signature (benesInGatherWire q σ))
    let stage2 :=
      (((benesCircuit (q + 1) σ).parallel (benesCircuit (q + 1) σ)).parallel
        (Circuit.id Zhegalkin.signature (2 ^ (q + 1)))).comp
        (Circuit.wiring Zhegalkin.signature (benesSplitRecWire q σ))
    let stage3 :=
      (Circuit.wiring Zhegalkin.signature (benesUnpackPairsWire (q + 1) σ)).comp
        ((swapLayerCircuit (2 ^ (q + 1)) σ).comp
          (Circuit.wiring Zhegalkin.signature (benesOutGatherWire q σ)))
    stage3.comp (stage2.comp stage1)

/-- Exact non-free gate count of `benesCircuit q σ`: `σ * benesSwitches q`. -/
@[simp]
theorem andCost_benesCircuit :
    (q σ : ℕ) → (benesCircuit q σ).program.cost andCost = σ * benesSwitches q
  | 0, σ => by simp [benesCircuit, benesSwitches]
  | 1, σ => by
    simp only [benesCircuit, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      andCost_swapLayerCircuit, zero_add, add_zero]
    rfl
  | q + 2, σ => by
    simp only [benesCircuit, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_parallel, andCost_swapLayerCircuit,
      andCost_benesCircuit (q + 1) σ, zero_add, add_zero]
    rw [benesSwitches]
    ring

/-- Closed-form non-free gate count of `benesCircuit q σ` for `q ≥ 1`:
`σ * (2 * q - 1) * 2 ^ (q - 1)`. -/
theorem andCost_benesCircuit_eq {q : ℕ} (hq : 1 ≤ q) (σ : ℕ) :
    (benesCircuit q σ).program.cost andCost = σ * (2 * q - 1) * 2 ^ (q - 1) := by
  rw [andCost_benesCircuit, benesSwitches_eq hq, Nat.mul_assoc]

/-- **Functional equivalence of `benesCircuit` and `benesEval`** on `2 ^ q` `σ`-bit records. -/
theorem eval_benesCircuit :
    (q σ : ℕ) → (ctrl : BitString (benesSwitches q)) → (v : Fin (2 ^ q) → BitString σ) →
      (benesCircuit q σ).eval Zhegalkin.interpretation
          (Fin.append ctrl (BitString.blocksEquiv.symm v)) =
        BitString.blocksEquiv.symm (benesEval q ctrl v)
  | 0, _, ctrl, v => by
    funext idx
    change Fin.append ctrl (BitString.blocksEquiv.symm v) (Fin.natAdd 0 idx) =
      BitString.blocksEquiv.symm v idx
    exact Fin.append_right ctrl (BitString.blocksEquiv.symm v) idx
  | 1, σ, ctrl, v => by
    let ctrl' : BitString (2 ^ 0) := ctrl
    have hg : Fin.append ctrl (BitString.blocksEquiv.symm v) ∘ benesGather1 σ =
        Fin.append ctrl' (BitString.blocksEquiv.symm fun i : Fin (2 ^ 0) =>
          Fin.append (evenHalf v i) (oddHalf v i)) := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        simp only [Function.comp_apply, benesGather1, Fin.addCases_left, Fin.append_left]
        exact Fin.append_left ctrl (BitString.blocksEquiv.symm v) c
      | right idx =>
        obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ 0) (n := σ + σ)).surjective idx
        cases b using Fin.addCases with
        | left b =>
          simp only [Function.comp_apply, benesGather1, Fin.addCases_right, Fin.append_right,
            benesPackPairsWire, Equiv.symm_apply_apply, Fin.addCases_left,
            BitString.blocksEquiv_symm_apply, Fin.append_left, evenHalf_eq_at]
        | right b =>
          simp only [Function.comp_apply, benesGather1, Fin.addCases_right, Fin.append_right,
            benesPackPairsWire, Equiv.symm_apply_apply, Fin.addCases_right,
            BitString.blocksEquiv_symm_apply, Fin.append_right, oddHalf_eq_at]
    rw [benesCircuit]
    simp only [Circuit.eval_comp, Circuit.eval_wiring, hg]
    rw [eval_swapLayerCircuit 0 σ ctrl' v]
    funext idx
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    simp only [Function.comp_apply, benesUnpackPairsWire, Equiv.symm_apply_apply,
      BitString.blocksEquiv_symm_apply, benesEval]
    rcases hr with rfl | rfl
    · simp only [↓reduceIte, Equiv.symm_apply_apply, Fin.append_left, evenHalf_eq_at]; rfl
    · simp only [Fin.reduceEq, ↓reduceIte, Equiv.symm_apply_apply, Fin.append_right,
        oddHalf_eq_at]; rfl
  | q + 2, σ, ctrl, v => by
    let cIn : BitString (2 ^ (q + 1)) := fun i =>
      ctrl (Fin.castAdd (2 ^ (q + 1))
        (Fin.castAdd (benesSwitches (q + 1) + benesSwitches (q + 1)) i))
    let cUp : BitString (benesSwitches (q + 1)) := fun i =>
      ctrl (Fin.castAdd (2 ^ (q + 1))
        (Fin.natAdd (2 ^ (q + 1)) (Fin.castAdd (benesSwitches (q + 1)) i)))
    let cLo : BitString (benesSwitches (q + 1)) := fun i =>
      ctrl (Fin.castAdd (2 ^ (q + 1))
        (Fin.natAdd (2 ^ (q + 1)) (Fin.natAdd (benesSwitches (q + 1)) i)))
    let cOut : BitString (2 ^ (q + 1)) := fun i =>
      ctrl (Fin.natAdd (2 ^ (q + 1) + (benesSwitches (q + 1) + benesSwitches (q + 1))) i)
    let v1 := swapLayer cIn v
    let u := benesEval (q + 1) cUp (evenHalf v1)
    let w := benesEval (q + 1) cLo (oddHalf v1)
    have hInL : (Fin.append ctrl (BitString.blocksEquiv.symm v) ∘ benesInGatherWire q σ) ∘
        Fin.castAdd ((benesSwitches (q + 1) + benesSwitches (q + 1)) + 2 ^ (q + 1)) =
        Fin.append cIn (BitString.blocksEquiv.symm fun i : Fin (2 ^ (q + 1)) =>
          Fin.append (evenHalf v i) (oddHalf v i)) := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_left, Fin.append_left, cIn]
        exact Fin.append_left ctrl (BitString.blocksEquiv.symm v) _
      | right idx =>
        obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        cases b using Fin.addCases with
        | left b =>
          simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_left, Fin.addCases_right,
            Fin.append_right, benesPackPairsWire, Equiv.symm_apply_apply,
            BitString.blocksEquiv_symm_apply, Fin.append_left, evenHalf_eq_at]
        | right b =>
          simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_left, Fin.addCases_right,
            Fin.append_right, benesPackPairsWire, Equiv.symm_apply_apply,
            BitString.blocksEquiv_symm_apply, Fin.append_right, oddHalf_eq_at]
    have hInR : (Fin.append ctrl (BitString.blocksEquiv.symm v) ∘ benesInGatherWire q σ) ∘
        Fin.natAdd (2 ^ (q + 1) + 2 ^ (q + 1) * (σ + σ)) =
        Fin.append (Fin.append cUp cLo) cOut := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        cases c using Fin.addCases with
        | left c =>
          simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_right, Fin.addCases_left,
            Fin.append_left, cUp]
          exact Fin.append_left ctrl (BitString.blocksEquiv.symm v) _
        | right c =>
          simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_right, Fin.addCases_left,
            Fin.append_left, Fin.append_right, cLo]
          exact Fin.append_left ctrl (BitString.blocksEquiv.symm v) _
      | right c =>
        simp only [Function.comp_apply, benesInGatherWire, Fin.addCases_right, Fin.append_right,
          cOut]
        exact Fin.append_left ctrl (BitString.blocksEquiv.symm v) _
    have hSplitUp : ((Fin.append (BitString.blocksEquiv.symm fun i : Fin (2 ^ (q + 1)) =>
          Fin.append (evenHalf v1 i) (oddHalf v1 i)) (Fin.append (Fin.append cUp cLo) cOut) ∘
          benesSplitRecWire q σ) ∘ Fin.castAdd (2 ^ (q + 1))) ∘
          Fin.castAdd (benesSwitches (q + 1) + 2 ^ (q + 1) * σ) =
        Fin.append cUp (BitString.blocksEquiv.symm (evenHalf v1)) := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        simp only [Function.comp_apply, benesSplitRecWire, Fin.addCases_left, Fin.append_right,
          Fin.append_left]
      | right idx =>
        obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [Function.comp_apply, benesSplitRecWire, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
          BitString.blocksEquiv_symm_apply]
    have hSplitLo : ((Fin.append (BitString.blocksEquiv.symm fun i : Fin (2 ^ (q + 1)) =>
          Fin.append (evenHalf v1 i) (oddHalf v1 i)) (Fin.append (Fin.append cUp cLo) cOut) ∘
          benesSplitRecWire q σ) ∘ Fin.castAdd (2 ^ (q + 1))) ∘
          Fin.natAdd (benesSwitches (q + 1) + 2 ^ (q + 1) * σ) =
        Fin.append cLo (BitString.blocksEquiv.symm (oddHalf v1)) := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        simp only [Function.comp_apply, benesSplitRecWire, Fin.addCases_left, Fin.addCases_right,
          Fin.append_right, Fin.append_left]
      | right idx =>
        obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [Function.comp_apply, benesSplitRecWire, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Equiv.symm_apply_apply, BitString.blocksEquiv_symm_apply,
          Fin.append_right]
    have hSplitOut : (Fin.append (BitString.blocksEquiv.symm fun i : Fin (2 ^ (q + 1)) =>
          Fin.append (evenHalf v1 i) (oddHalf v1 i)) (Fin.append (Fin.append cUp cLo) cOut) ∘
          benesSplitRecWire q σ) ∘
          Fin.natAdd ((benesSwitches (q + 1) + 2 ^ (q + 1) * σ) +
            (benesSwitches (q + 1) + 2 ^ (q + 1) * σ)) = cOut := by
      funext c
      simp only [Function.comp_apply, benesSplitRecWire, Fin.addCases_right, Fin.append_right]
    have hOutG : Fin.append (Fin.append (BitString.blocksEquiv.symm u)
          (BitString.blocksEquiv.symm w)) cOut ∘ benesOutGatherWire q σ =
        Fin.append cOut (BitString.blocksEquiv.symm fun i : Fin (2 ^ (q + 1)) =>
          Fin.append (evenHalf (interleave fun j => (u j, w j)) i)
            (oddHalf (interleave fun j => (u j, w j)) i)) := by
      funext k
      cases k using Fin.addCases with
      | left c =>
        simp only [Function.comp_apply, benesOutGatherWire, Fin.addCases_left, Fin.append_right,
          Fin.append_left]
      | right idx =>
        obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
        cases b using Fin.addCases with
        | left b =>
          simp only [Function.comp_apply, benesOutGatherWire, Fin.addCases_right,
            Equiv.symm_apply_apply, Fin.addCases_left, Fin.append_left, Fin.append_right,
            BitString.blocksEquiv_symm_apply, evenHalf_interleave]
        | right b =>
          simp only [Function.comp_apply, benesOutGatherWire, Fin.addCases_right,
            Equiv.symm_apply_apply, Fin.addCases_right, Fin.append_left, Fin.append_right,
            BitString.blocksEquiv_symm_apply, oddHalf_interleave]
    dsimp only [v1, u, w] at hSplitUp hSplitLo hSplitOut hOutG
    rw [benesCircuit]
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel, Function.comp_id]
    rw [hInL, hInR, eval_swapLayerCircuit (q + 1) σ cIn v, hSplitUp, hSplitLo, hSplitOut,
      eval_benesCircuit (q + 1) σ cUp, eval_benesCircuit (q + 1) σ cLo, hOutG,
      eval_swapLayerCircuit (q + 1) σ cOut]
    funext idx
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    simp only [Function.comp_apply, benesUnpackPairsWire, Equiv.symm_apply_apply,
      BitString.blocksEquiv_symm_apply, benesEval]
    rcases hr with rfl | rfl
    · simp only [↓reduceIte, Equiv.symm_apply_apply, Fin.append_left, evenHalf_eq_at]; rfl
    · simp only [Fin.reduceEq, ↓reduceIte, Equiv.symm_apply_apply, Fin.append_right,
        oddHalf_eq_at]; rfl

/-! ### Zero-Cost Padding & End-to-End `mSCS` Circuit Composition (Section 4 & Section 5.3, L864) -/

private def padMaxOutWire (N P σ : ℕ) (h : N ≤ P) :
    Fin (P * σ) → Fin (N * σ + (P - N) * σ) :=
  Fin.cast (by rw [← Nat.add_mul, Nat.add_sub_cancel' h])

private def padMaxCircuit (N P σ : ℕ) (h : N ≤ P) :
    Circuit Zhegalkin.signature (N * σ) (P * σ) :=
  let tail : Circuit Zhegalkin.signature 0 ((P - N) * σ) :=
    Circuit.pi fun _ => constTrueCircuit 0
  let comb : Circuit Zhegalkin.signature (N * σ + 0) (N * σ + (P - N) * σ) :=
    (Circuit.id Zhegalkin.signature (N * σ)).parallel tail
  (Circuit.wiring Zhegalkin.signature (padMaxOutWire N P σ h)).comp
    (comb.comp (Circuit.wiring Zhegalkin.signature (Fin.cast (Nat.add_zero (N * σ)))))

@[simp]
private theorem andCost_padMaxCircuit (N P σ : ℕ) (h : N ≤ P) :
    (padMaxCircuit N P σ h).program.cost andCost = 0 := by
  simp only [padMaxCircuit, Circuit.cost_program_comp, Circuit.cost_program_wiring,
    Circuit.cost_program_parallel, Circuit.cost_program_pi,
    andCost_constTrueCircuit, Finset.sum_const_zero, add_zero]

private theorem eval_padMaxCircuit (N P σ : ℕ) (h : N ≤ P) (v : Fin N → BitString σ) :
    (padMaxCircuit N P σ h).eval Zhegalkin.interpretation (BitString.blocksEquiv.symm v) =
      BitString.blocksEquiv.symm fun idx : Fin P =>
        if hlt : idx.val < N then v ⟨idx.val, hlt⟩ else allOnesBitString σ := by
  funext idx
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [padMaxCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
    Function.comp_apply, Function.comp_id, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  by_cases hlt : i.val < N
  · have hlt_mul : i.val * σ + b.val < N * σ := by
      have hi1 : (i.val + 1) * σ ≤ N * σ := Nat.mul_le_mul_right σ hlt
      nlinarith [b.isLt]
    have hcast_eq : padMaxOutWire N P σ h (finProdFinEquiv (i, b)) =
        Fin.castAdd ((P - N) * σ) ⟨i.val * σ + b.val, hlt_mul⟩ := by
      apply Fin.ext
      simp [padMaxOutWire]; ring
    rw [hcast_eq, Fin.append_left]
    have hin_eq : Fin.cast (Nat.add_zero (N * σ))
        (Fin.castAdd 0 ⟨i.val * σ + b.val, hlt_mul⟩) =
        finProdFinEquiv (⟨i.val, hlt⟩, b) := by
      apply Fin.ext
      simp; ring
    simp only [Function.comp_apply]
    rw [hin_eq, BitString.blocksEquiv_symm_apply]
    simp [hlt]
  · have hge_mul : N * σ ≤ i.val * σ + b.val := by
      have hiN : N ≤ i.val := by omega
      have hmul : N * σ ≤ i.val * σ := Nat.mul_le_mul_right σ hiN
      omega
    have hlt_tot : i.val * σ + b.val - N * σ < (P - N) * σ := by
      have hiP : (i.val + 1) * σ ≤ P * σ := Nat.mul_le_mul_right σ i.isLt
      have hbc : i.val * σ + b.val < P * σ := by nlinarith [b.isLt]
      have hmulP : P * σ = N * σ + (P - N) * σ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' h]
      omega
    have hcast_eq : padMaxOutWire N P σ h (finProdFinEquiv (i, b)) =
        Fin.natAdd (N * σ) ⟨i.val * σ + b.val - N * σ, hlt_tot⟩ := by
      apply Fin.ext
      simp only [padMaxOutWire, Fin.val_cast, finProdFinEquiv_val', Fin.val_natAdd]
      omega
    rw [hcast_eq, Fin.append_right]
    simp only [Circuit.eval_pi, eval_constTrueCircuit, hlt, ↓reduceDIte, allOnesBitString_apply]

private def padZeroCircuit (N P σ : ℕ) (h : N ≤ P) :
    Circuit Zhegalkin.signature (N * σ) (P * σ) :=
  let tail : Circuit Zhegalkin.signature 0 ((P - N) * σ) :=
    Circuit.pi fun _ => constFalseCircuit 0
  let comb : Circuit Zhegalkin.signature (N * σ + 0) (N * σ + (P - N) * σ) :=
    (Circuit.id Zhegalkin.signature (N * σ)).parallel tail
  (Circuit.wiring Zhegalkin.signature (padMaxOutWire N P σ h)).comp
    (comb.comp (Circuit.wiring Zhegalkin.signature (Fin.cast (Nat.add_zero (N * σ)))))

@[simp]
private theorem andCost_padZeroCircuit (N P σ : ℕ) (h : N ≤ P) :
    (padZeroCircuit N P σ h).program.cost andCost = 0 := by
  simp only [padZeroCircuit, Circuit.cost_program_comp, Circuit.cost_program_wiring,
    Circuit.cost_program_parallel, Circuit.cost_program_pi,
    andCost_constFalseCircuit, Finset.sum_const_zero, add_zero]

private theorem eval_padZeroCircuit (N P σ : ℕ) (h : N ≤ P) (v : Fin N → BitString σ) :
    (padZeroCircuit N P σ h).eval Zhegalkin.interpretation (BitString.blocksEquiv.symm v) =
      BitString.blocksEquiv.symm fun idx : Fin P =>
        if hlt : idx.val < N then v ⟨idx.val, hlt⟩ else zeroBitString σ := by
  funext idx
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [padZeroCircuit, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
    Function.comp_apply, Function.comp_id, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  by_cases hlt : i.val < N
  · have hlt_mul : i.val * σ + b.val < N * σ := by
      have hi1 : (i.val + 1) * σ ≤ N * σ := Nat.mul_le_mul_right σ hlt
      nlinarith [b.isLt]
    have hcast_eq : padMaxOutWire N P σ h (finProdFinEquiv (i, b)) =
        Fin.castAdd ((P - N) * σ) ⟨i.val * σ + b.val, hlt_mul⟩ := by
      apply Fin.ext
      simp [padMaxOutWire]; ring
    rw [hcast_eq, Fin.append_left]
    have hin_eq : Fin.cast (Nat.add_zero (N * σ))
        (Fin.castAdd 0 ⟨i.val * σ + b.val, hlt_mul⟩) =
        finProdFinEquiv (⟨i.val, hlt⟩, b) := by
      apply Fin.ext
      simp; ring
    simp only [Function.comp_apply]
    rw [hin_eq, BitString.blocksEquiv_symm_apply]
    simp [hlt]
  · have hge_mul : N * σ ≤ i.val * σ + b.val := by
      have hiN : N ≤ i.val := by omega
      have hmul : N * σ ≤ i.val * σ := Nat.mul_le_mul_right σ hiN
      omega
    have hlt_tot : i.val * σ + b.val - N * σ < (P - N) * σ := by
      have hiP : (i.val + 1) * σ ≤ P * σ := Nat.mul_le_mul_right σ i.isLt
      have hbc : i.val * σ + b.val < P * σ := by nlinarith [b.isLt]
      have hmulP : P * σ = N * σ + (P - N) * σ := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' h]
      omega
    have hcast_eq : padMaxOutWire N P σ h (finProdFinEquiv (i, b)) =
        Fin.natAdd (N * σ) ⟨i.val * σ + b.val - N * σ, hlt_tot⟩ := by
      apply Fin.ext
      simp only [padMaxOutWire, Fin.val_cast, finProdFinEquiv_val', Fin.val_natAdd]
      omega
    rw [hcast_eq, Fin.append_right]
    simp only [Circuit.eval_pi, eval_constFalseCircuit, hlt, ↓reduceDIte, zeroBitString_apply]

private def sliceCircuit (N P σ : ℕ) (h : N ≤ P) :
    Circuit Zhegalkin.signature (P * σ) (N * σ) :=
  Circuit.wiring Zhegalkin.signature (Fin.castLE (Nat.mul_le_mul_right σ h))

@[simp]
private theorem andCost_sliceCircuit (N P σ : ℕ) (h : N ≤ P) :
    (sliceCircuit N P σ h).program.cost andCost = 0 := by
  simp only [sliceCircuit, Circuit.cost_program_wiring]

private theorem eval_sliceCircuit (N P σ : ℕ) (h : N ≤ P) (v : Fin P → BitString σ) :
    (sliceCircuit N P σ h).eval Zhegalkin.interpretation (BitString.blocksEquiv.symm v) =
      BitString.blocksEquiv.symm fun idx : Fin N => v (Fin.castLE h idx) := by
  funext idx
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hcast : Fin.castLE (Nat.mul_le_mul_right σ h) (finProdFinEquiv (i, b)) =
      finProdFinEquiv (Fin.castLE h i, b) := by
    apply Fin.ext
    simp
  simp only [sliceCircuit, Circuit.eval_wiring, Function.comp_apply, hcast,
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Complete plain `mSCS` Boolean circuit composing Stage 1 (`kbsCircuit`), Stage 2
(`compareCircuit`), and Stage 3 (`benesCircuit`) for arbitrary `m` parties and arbitrary set size
`n` (`m * n ≤ 2 ^ p`, `n ≤ 2 ^ q`), using zero-cost `allOnesBitString`/`zeroBitString` padding
for power-of-two sorting and Beneš networks (Section 4, Figure 3). -/
def mscsCircuit (m n p q k σ : ℕ) (hmn : m * n ≤ 2 ^ p) (hn : n ≤ 2 ^ q) :
    Circuit Zhegalkin.signature (benesSwitches q + (m * n) * σ) (2 ^ q * σ) :=
  let stage1 := (kbsCircuit k p σ).comp (padMaxCircuit (m * n) (2 ^ p) σ hmn)
  let stage2 := (compareCircuit m n σ).comp (sliceCircuit (m * n) (2 ^ p) σ hmn)
  let stage3Pad := padZeroCircuit n (2 ^ q) σ hn
  let sortComp : Circuit Zhegalkin.signature ((m * n) * σ) (2 ^ q * σ) :=
    stage3Pad.comp (stage2.comp stage1)
  (benesCircuit q σ).comp ((Circuit.id Zhegalkin.signature (benesSwitches q)).parallel sortComp)

/-- Exact non-free gate count of `mscsCircuit`: sum of Stage 1 (Sort), Stage 2 (Compare), and
Stage 3 (Shuffle), with zero overhead from padding. -/
theorem andCost_mscsCircuit (m n p q k σ : ℕ) (hmn : m * n ≤ 2 ^ p) (hn : n ≤ 2 ^ q) :
    (mscsCircuit m n p q k σ hmn hn).program.cost andCost =
      (kbsCircuit k p σ).program.cost andCost +
      (compareCircuit m n σ).program.cost andCost +
      (benesCircuit q σ).program.cost andCost := by
  simp only [mscsCircuit, Circuit.cost_program_comp, Circuit.cost_program_parallel,
    Circuit.cost_program_wiring, andCost_padMaxCircuit, andCost_sliceCircuit,
    andCost_padZeroCircuit, zero_add, add_zero]

/-- **End-to-end evaluation of `mscsCircuit`** for arbitrary `m ≥ 1`, `n ≥ 1`
(`m * n ≤ 2 ^ p`, `n ≤ 2 ^ q`): sorts the padded `m * n` inputs via `kbs`, extracts masked
intersection elements via `compareMasked`, pads to `2 ^ q` with `0^σ`, and shuffles via
`benesEval q ctrl`. -/
theorem eval_mscsCircuit {m n : ℕ} (hm : 0 < m) (hn_pos : 0 < n) (p q k σ : ℕ)
    (hmn : m * n ≤ 2 ^ p) (hn : n ≤ 2 ^ q) (ctrl : BitString (benesSwitches q))
    (input : Fin (m * n) → BitString σ) :
    let paddedInput : Fin (2 ^ p) → BitString σ := fun idx =>
      if h : idx.val < m * n then input ⟨idx.val, h⟩ else allOnesBitString σ
    let sorted : Fin (m * n) → BitString σ := fun idx =>
      kbs bitStringToNat k p paddedInput (Fin.castLE hmn idx)
    let cmpOut : Fin n → BitString σ := compareMasked hm hn_pos (zeroBitString σ) sorted
    let paddedOut : Fin (2 ^ q) → BitString σ := fun idx =>
      if h : idx.val < n then cmpOut ⟨idx.val, h⟩ else zeroBitString σ
    (mscsCircuit m n p q k σ hmn hn).eval Zhegalkin.interpretation
        (Fin.append ctrl (BitString.blocksEquiv.symm input)) =
      BitString.blocksEquiv.symm (benesEval q ctrl paddedOut) := by
  have hL : Fin.append ctrl (BitString.blocksEquiv.symm input) ∘
      Fin.castAdd (m * n * σ) = ctrl :=
    funext fun c => Fin.append_left _ _ c
  have hR : Fin.append ctrl (BitString.blocksEquiv.symm input) ∘
      Fin.natAdd (benesSwitches q) = BitString.blocksEquiv.symm input :=
    funext fun c => Fin.append_right _ _ c
  simp only [mscsCircuit, Circuit.eval_comp, Circuit.eval_parallel, Circuit.eval_wiring,
    Function.comp_id, hL, hR, eval_padMaxCircuit, eval_kbsCircuit, eval_sliceCircuit,
    eval_compareCircuit hm hn_pos, eval_padZeroCircuit, eval_benesCircuit]

/-- **Combined non-free gate upper bound for `mSCS`** (Section 5.3, L864):
for all `m ≥ 2`, `n ≥ 1`, `σ ≥ 1`, and padded sizes `N_pad = 2 ^ p ≥ m * n`,
`n_pad = 2 ^ q ≥ n` with `2 * n_pad ≤ N_pad` (automatically satisfied by `q = Nat.clog 2 n`), the
non-free gate count of `mscsCircuit` satisfies
`cost ≤ σ * ((N_pad / 2) * (log₂ N_pad) ^ 2 + 8 * N_pad / 3 + n_pad)`. -/
theorem mscs_total_andCost_le_paper_bound {m n p q k σ : ℕ}
    (hm : 2 ≤ m) (hn_pos : 1 ≤ n) (hσ : 1 ≤ σ)
    (hmn : m * n ≤ 2 ^ p) (hn : n ≤ 2 ^ q) (hq_le : 2 * 2 ^ q ≤ 2 ^ p) :
    let N_pad : ℝ := (2 ^ p : ℕ)
    let n_pad : ℝ := (2 ^ q : ℕ)
    ((mscsCircuit m n p q k σ hmn hn).program.cost andCost : ℝ) ≤
      (σ : ℝ) * ((N_pad / 2) * (Real.logb 2 N_pad) ^ 2 + 8 * N_pad / 3 + n_pad) := by
  dsimp only
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpeq : p = 0 := by omega
    rw [hpeq] at hmn
    have : 2 * 1 ≤ m * n := Nat.mul_le_mul hm hn_pos
    omega
  rw [andCost_mscsCircuit, Nat.cast_add, Nat.cast_add]
  have hsort := andCost_kbsCircuit_real_eq k hp_pos σ
  have hlogN : Real.logb 2 ((2 ^ p : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlogHalf : Real.logb 2 (((2 ^ p : ℕ) : ℝ) / 2) = (p : ℝ) - 1 := by
    have hdiv : ((2 ^ p : ℕ) : ℝ) / 2 = (2 : ℝ) ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ p' =>
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
    rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hp_pos, Nat.cast_one]
  have hsort_eq : ((kbsCircuit k p σ).program.cost andCost : ℝ) =
      (σ : ℝ) * ((((2 ^ p : ℕ) : ℝ) / 2) * (p : ℝ) ^ 2 -
        (((2 ^ p : ℕ) : ℝ) / 2) * (p : ℝ) + 2 * ((2 ^ p : ℕ) : ℝ) - 2) := by
    rw [hsort, hlogN, hlogHalf]
    ring
  have hcmp_le : ((compareCircuit m n σ).program.cost andCost : ℝ) ≤
      (σ : ℝ) * (((2 ^ p : ℕ) : ℝ) + ((2 ^ q : ℕ) : ℝ)) := by
    rw [andCost_compareCircuit (by omega) hn_pos hσ]
    have hnat : ((m + 1) * σ - 1) * (n - 1) + (2 * σ - 1) ≤ σ * (2 ^ p + 2 ^ q) := by
      have h1 : (m + 1) * σ - 1 ≤ (m + 1) * σ := Nat.sub_le _ _
      have h2 : 2 * σ - 1 ≤ 2 * σ := Nat.sub_le _ _
      have h3 : ((m + 1) * σ - 1) * (n - 1) ≤ (m + 1) * σ * (n - 1) :=
        Nat.mul_le_mul_right _ h1
      have h4 : (m + 1) * σ * (n - 1) + 2 * σ ≤ σ * (m * n + n) := by
        cases hn_eq : n with
        | zero => omega
        | succ n' =>
          simp only [Nat.add_sub_cancel]
          have : m * (n' + 1) + (n' + 1) = (m + 1) * n' + m + 1 := by ring
          rw [this]
          have hle : 2 * σ ≤ (m + 1) * σ := Nat.mul_le_mul_right σ (by omega)
          nlinarith
      have hpad : σ * (m * n + n) ≤ σ * (2 ^ p + 2 ^ q) :=
        Nat.mul_le_mul_left σ (Nat.add_le_add hmn hn)
      omega
    exact_mod_cast hnat
  have hshuf_le : ((benesCircuit q σ).program.cost andCost : ℝ) ≤
      (σ : ℝ) * ((q : ℝ) * ((2 ^ q : ℕ) : ℝ)) := by
    rw [andCost_benesCircuit]
    have hnat : σ * benesSwitches q ≤ σ * (q * 2 ^ q) :=
      Nat.mul_le_mul_left σ (benesSwitches_le q)
    exact_mod_cast hnat
  have hq_lt_p : q + 1 ≤ p := by
    have h2 : 2 ^ (q + 1) ≤ 2 ^ p := by rwa [Nat.pow_succ, Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hdiff_ge : (((2 ^ p : ℕ) : ℝ) / 2) * (p : ℝ) - (q : ℝ) * ((2 ^ q : ℕ) : ℝ) ≥
      ((2 ^ p : ℕ) : ℝ) / 2 := by
    have h2q_le : ((2 ^ q : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) / 2 := by
      have h2r : (2 : ℝ) * ((2 ^ q : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
        exact_mod_cast hq_le
      linarith
    have hqp : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hq_lt_p
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  have hσ0' : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg σ
  have hN0 : (0 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hlogN, hsort_eq]
  nlinarith

private theorem two_pow_clog_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hprev : 2 ^ (Nat.clog 2 n).pred < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      cases hc : Nat.clog 2 n with
      | zero => omega
      | succ c => rw [Nat.pred_succ, Nat.pow_succ, Nat.mul_comm]
    omega

/-- **Unpadded combined gate upper bound via tight ceiling-log padding**
(`p = ⌈log₂ (m * n)⌉`, `q = ⌈log₂ n⌉`): valid for ALL `m ≥ 2`, `n ≥ 1`, `σ ≥ 1` (without
restricting `m` or `n` to powers of two), satisfying both the padded `N_pad, n_pad` bound and
`cost ≤ σ * (N * (log₂ (2 * N)) ^ 2 + 16 * N / 3 + 2 * n)` where `N = m * n`. -/
theorem mscs_total_andCost_le_unpadded_bound {m n k σ : ℕ}
    (hm : 2 ≤ m) (hn_pos : 1 ≤ n) (hσ : 1 ≤ σ) :
    let p := Nat.clog 2 (m * n)
    let q := Nat.clog 2 n
    let N : ℝ := (m * n : ℕ)
    ((mscsCircuit m n p q k σ (Nat.le_pow_clog (by decide) _)
        (Nat.le_pow_clog (by decide) _)).program.cost andCost : ℝ) ≤
      (σ : ℝ) * (N * (Real.logb 2 (2 * N)) ^ 2 + 16 * N / 3 + 2 * (n : ℝ)) := by
  intro p q N
  have hn_lt : 2 ^ q < 2 * n := two_pow_clog_lt_two_mul hn_pos
  have hmn_pos : 1 ≤ m * n := Nat.mul_pos (by omega) hn_pos
  have hmn_lt : 2 ^ p < 2 * (m * n) := two_pow_clog_lt_two_mul hmn_pos
  have hq_le : 2 * 2 ^ q ≤ 2 ^ p := by
    by_cases hn1 : n = 1
    · have hq0 : q = 0 := by simp [q, hn1]
      have hle : 2 ≤ m * n := by nlinarith
      have hmn_le : m * n ≤ 2 ^ p := Nat.le_pow_clog (by decide) _
      simp [hq0]; omega
    · have h2q : 2 ^ q < 2 * n := hn_lt
      have h2n_le : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
      have h2q_lt_p : 2 ^ q < 2 ^ p := lt_of_lt_of_le (lt_of_lt_of_le h2q h2n_le)
        (Nat.le_pow_clog (by decide) _)
      have hqp : q < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2q_lt_p
      have hq1 : q + 1 ≤ p := hqp
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq1
      rwa [Nat.pow_succ, Nat.mul_comm] at this
  have hpad := mscs_total_andCost_le_paper_bound (k := k) (σ := σ) hm hn_pos hσ
    (Nat.le_pow_clog (by decide) (m * n)) (Nat.le_pow_clog (by decide) n) hq_le
  have hNp_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have hNp_lt : ((2 ^ p : ℕ) : ℝ) < 2 * N := by
    dsimp [N]
    push_cast
    exact_mod_cast hmn_lt
  have hnq_lt : ((2 ^ q : ℕ) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn_lt
  have hlog_le : Real.logb 2 ((2 ^ p : ℕ) : ℝ) ≤ Real.logb 2 (2 * N) :=
    Real.logb_le_logb_of_le (by norm_num) hNp_pos hNp_lt.le
  have hlog_nn : 0 ≤ Real.logb 2 ((2 ^ p : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact Real.logb_nonneg (by norm_num) h1
  have hsq_le : (Real.logb 2 ((2 ^ p : ℕ) : ℝ)) ^ 2 ≤ (Real.logb 2 (2 * N)) ^ 2 := by
    nlinarith
  have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg σ
  have hterm1 : (((2 ^ p : ℕ) : ℝ) / 2) * (Real.logb 2 ((2 ^ p : ℕ) : ℝ)) ^ 2 ≤
      N * (Real.logb 2 (2 * N)) ^ 2 := by
    have hhalf : ((2 ^ p : ℕ) : ℝ) / 2 ≤ N := by linarith
    calc
      (((2 ^ p : ℕ) : ℝ) / 2) * (Real.logb 2 ((2 ^ p : ℕ) : ℝ)) ^ 2
        ≤ N * (Real.logb 2 ((2 ^ p : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
      _ ≤ N * (Real.logb 2 (2 * N)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
  have hinner :
      (((2 ^ p : ℕ) : ℝ) / 2) * (Real.logb 2 ((2 ^ p : ℕ) : ℝ)) ^ 2 +
        8 * ((2 ^ p : ℕ) : ℝ) / 3 + ((2 ^ q : ℕ) : ℝ) ≤
      N * (Real.logb 2 (2 * N)) ^ 2 + 16 * N / 3 + 2 * (n : ℝ) := by
    linarith
  exact hpad.trans (mul_le_mul_of_nonneg_left hinner hσ0)

/-- Non-degenerate concrete witness for Stage 2 (`compareCircuit`), Stage 3 (`benesCircuit`), and
the 3-party padded `mscsCircuit` (`m = 3, n = 5, p = 4, q = 3, σ = 8`, where neither `m` nor `n`
is a power of two). -/
theorem compareShuffle_nonvacuity_witness :
    (compareCircuit 3 4 8).program.cost andCost = 108 ∧
      (benesCircuit 2 8).program.cost andCost = 48 ∧
      (mscsCircuit 3 5 4 3 2 8 (by decide) (by decide)).program.cost andCost =
        (kbsCircuit 2 4 8).program.cost andCost + 139 + 160 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [andCost_compareCircuit_three_parties (by omega) (by omega)]
  · rw [andCost_benesCircuit_eq (by omega)]; rfl
  · rw [andCost_mscsCircuit, andCost_compareCircuit_three_parties (by omega) (by omega),
      andCost_benesCircuit_eq (by omega)]
    norm_num

end Papers.arxiv_2309_07406
