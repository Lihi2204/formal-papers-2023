module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.ExchangeAxioms

/-!
# Alternating Zero-Sum Exchange Cycles from `(Δ-EXC)`

Formalization of Lemma 4 from Yuni Iwamasa, *Characterizations of the set
of integer points in an integral bisubmodular polyhedron* (`arXiv:2303.06320v1`, Section 3.1):

Given `B ⊆ V → ℤ` satisfying `(Δ-EXC)` and distinct `q, r ∈ B`, walking the finite bipartite
transition system alternating between `Φ_B(q, r)` and `Φ_B(r, q)` over `supp(r - q)` produces
nonempty finite families `α₁, ..., αₖ ∈ Φ_B(q, r)` and `β₁, ..., βₗ ∈ Φ_B(r, q)` with
`∑ αᵢ + ∑ βⱼ = 0`.

## Main declarations

- `Papers.arxiv_2303_06320.HasDeltaExchange.exists_zero_sum_steps`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 3.1 (`\label{lem:exchange}`, lines 437–491):
  `Papers.arxiv_2303_06320.HasDeltaExchange.exists_zero_sum_steps`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section ExchangeCycle

variable {V : Type*} [Fintype V]

/-- Alternating zero-sum step cycle: if `B ⊆ V → ℤ` satisfies `(Δ-EXC)` and `q, r ∈ B` are
distinct, there exist nonempty finite families `α : Fin k → (V → ℤ)` in `Φ_B(q, r)` and
`β : Fin l → (V → ℤ)` in `Φ_B(r, q)` such that `∑ αᵢ + ∑ βⱼ = 0`. -/
theorem HasDeltaExchange.exists_zero_sum_steps {B : Set (V → ℤ)} (hB : HasDeltaExchange B)
    {q r : V → ℤ} (hq : q ∈ B) (hr : r ∈ B) (hne : q ≠ r) :
    ∃ (k l : ℕ) (α : Fin k → (V → ℤ)) (β : Fin l → (V → ℤ)),
      0 < k ∧ 0 < l ∧
      (∀ i, α i ∈ feasibleDirStepSet B q r) ∧
      (∀ j, β j ∈ feasibleDirStepSet B r q) ∧
      ∑ i : Fin k, α i + ∑ j : Fin l, β j = 0 := by
  classical
  have hex_u0 : ∃ u₀ : V, u₀ ∈ Function.support (r - q) := by
    by_contra hnone
    push Not at hnone
    apply hne
    ext u
    have hu := hnone u
    rw [Function.mem_support, not_not, Pi.sub_apply, sub_eq_zero] at hu
    exact hu.symm
  obtain ⟨u₀, hu₀⟩ := hex_u0
  have hstep_q : ∀ u ∈ Function.support (r - q),
      ∃ α ∈ feasibleDirStepSet B q r, u ∈ Function.support α :=
    fun u hu ↦ hB q hq r hr u hu
  have hsupp_qr : Function.support (q - r) = Function.support (r - q) := by
    ext u
    simp [Function.mem_support, sub_eq_zero, eq_comm]
  have hstep_r : ∀ u ∈ Function.support (r - q),
      ∃ β ∈ feasibleDirStepSet B r q, u ∈ Function.support β :=
    fun u hu ↦ hB r hr q hq u (hsupp_qr ▸ hu)
  have hsupp_dir_sub_q : ∀ {α : V → ℤ}, α ∈ dirStepSet q r →
      Function.support α ⊆ Function.support (r - q) := fun hα u hu ↦ by
    have hpos := (mem_dirStepSet_iff_forall_support.mp hα).2 u hu
    rw [Function.mem_support, Pi.sub_apply]
    intro heq
    rw [heq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsupp_dir_sub_r : ∀ {β : V → ℤ}, β ∈ dirStepSet r q →
      Function.support β ⊆ Function.support (r - q) := fun hβ u hu ↦ by
    have hpos := (mem_dirStepSet_iff_forall_support.mp hβ).2 u hu
    rw [Function.mem_support, Pi.sub_apply]
    intro heq
    rw [sub_eq_zero.mp heq, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcard_supp_le : ∀ {α : V → ℤ}, α ∈ rootStepSet V →
      (Finset.univ.filter fun v ↦ α v ≠ 0).card = 1 ∨
      (Finset.univ.filter fun v ↦ α v ≠ 0).card = 2 := by
    intro α hα
    have hsum : (Finset.univ.filter fun v ↦ α v ≠ 0).card = l1NormInt α := by
      rw [l1NormInt_def, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv := (mem_rootStepSet_iff.mp hα).1 v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with h | h | h <;> simp [h]
    rw [hsum]
    exact l1NormInt_eq_one_or_two_of_mem_rootStepSet hα
  have hother : ∀ {α : V → ℤ} {u : V}, α ∈ rootStepSet V → u ∈ Function.support α →
      ∃ v : V, v ∈ Function.support α ∧
        ((Finset.univ.filter fun w ↦ α w ≠ 0).card = 1 → v = u) ∧
        ((Finset.univ.filter fun w ↦ α w ≠ 0).card = 2 → v ≠ u) := by
    intro α u hα hu
    let F := Finset.univ.filter fun w ↦ α w ≠ 0
    have huF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    rcases hcard_supp_le hα with h1 | h2
    · exact ⟨u, hu, fun _ ↦ rfl, fun h ↦ by omega⟩
    · have hne_er : (F.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem huF, h2]
        norm_num
      obtain ⟨v, hv⟩ := hne_er
      have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
      have hv_supp : v ∈ Function.support α := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      exact ⟨v, hv_supp, fun h1 ↦ by omega, fun _ ↦ hv_ne⟩
  let nextQ : {α : V → ℤ // α ∈ feasibleDirStepSet B q r} × V →
      {β : V → ℤ // β ∈ feasibleDirStepSet B r q} × V := fun ⟨_, u⟩ ↦
    if hu : u ∈ Function.support (r - q) then
      let β := Classical.choose (hstep_r u hu)
      let hβ := Classical.choose_spec (hstep_r u hu)
      (⟨β, hβ.1⟩, Classical.choose (hother hβ.1.1.1 hβ.2))
    else
      let β₀ := Classical.choose (hstep_r u₀ hu₀)
      (⟨β₀, (Classical.choose_spec (hstep_r u₀ hu₀)).1⟩, u₀)
  let nextR : {β : V → ℤ // β ∈ feasibleDirStepSet B r q} × V →
      {α : V → ℤ // α ∈ feasibleDirStepSet B q r} × V := fun ⟨_, v⟩ ↦
    if hv : v ∈ Function.support (r - q) then
      let α := Classical.choose (hstep_q v hv)
      let hα := Classical.choose_spec (hstep_q v hv)
      (⟨α, hα.1⟩, Classical.choose (hother hα.1.1.1 hα.2))
    else
      let α₀ := Classical.choose (hstep_q u₀ hu₀)
      (⟨α₀, (Classical.choose_spec (hstep_q u₀ hu₀)).1⟩, u₀)
  let State := {α : V → ℤ // α ∈ feasibleDirStepSet B q r} × V
  have hfin_Q : (feasibleDirStepSet B q r).Finite := finite_feasibleDirStepSet B q r
  have hfin_R : (feasibleDirStepSet B r q).Finite := finite_feasibleDirStepSet B r q
  let _ : Fintype {α : V → ℤ // α ∈ feasibleDirStepSet B q r} := hfin_Q.fintype
  let _ : Fintype {β : V → ℤ // β ∈ feasibleDirStepSet B r q} := hfin_R.fintype
  let α₀ := Classical.choose (hstep_q u₀ hu₀)
  have hα₀ := Classical.choose_spec (hstep_q u₀ hu₀)
  let v₀ := Classical.choose (hother hα₀.1.1.1 hα₀.2)
  have hv₀ := Classical.choose_spec (hother hα₀.1.1.1 hα₀.2)
  let s₀ : State := (⟨α₀, hα₀.1⟩, v₀)
  let step : State → State := fun s ↦ nextR (nextQ s)
  let seq : ℕ → State := fun n ↦ step^[n] s₀
  have hseq_inv : ∀ n : ℕ, (seq n).2 ∈ Function.support (seq n).1.1 ∧
      (seq n).2 ∈ Function.support (r - q) ∧
      (seq n).1.1 ∈ feasibleDirStepSet B q r := by
    intro n
    induction n with
    | zero =>
      exact ⟨hv₀.1, hsupp_dir_sub_q hα₀.1.1 hv₀.1, hα₀.1⟩
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply', step]
      have hvn : (step^[n] s₀).2 ∈ Function.support (r - q) := ih.2.1
      dsimp only [nextQ, nextR]
      rw [dite_eq_left_of_eq_true (eq_true hvn)]
      let β := Classical.choose (hstep_r (step^[n] s₀).2 hvn)
      have hβ := Classical.choose_spec (hstep_r (step^[n] s₀).2 hvn)
      let w := Classical.choose (hother hβ.1.1.1 hβ.2)
      have hw := Classical.choose_spec (hother hβ.1.1.1 hβ.2)
      have hw_supp : w ∈ Function.support (r - q) := hsupp_dir_sub_r hβ.1.1 hw.1
      rw [dite_eq_left_of_eq_true (eq_true hw_supp)]
      let α' := Classical.choose (hstep_q w hw_supp)
      have hα' := Classical.choose_spec (hstep_q w hw_supp)
      let v' := Classical.choose (hother hα'.1.1.1 hα'.2)
      have hv' := Classical.choose_spec (hother hα'.1.1.1 hα'.2)
      exact ⟨hv'.1, hsupp_dir_sub_q hα'.1.1 hv'.1, hα'.1⟩
  have hnot_inj : ¬ Function.Injective seq := not_injective_infinite_finite seq
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab, hne_ab⟩ := hnot_inj
  wlog hlt_ab : a < b generalizing a b with H
  · exact H b a hab.symm hne_ab.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hne_ab.symm)
  let m : ℕ := b - a
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt_ab
  have hper : seq (a + m) = seq a := by
    rw [Nat.add_sub_cancel' hlt_ab.le]
    exact hab.symm
  let st : Fin m → State := fun i ↦ seq (a + i.1)
  let nx : Fin m → State := fun i ↦ seq (a + i.1 + 1)
  have hnx_eq : ∀ i : Fin m, nx i = step (st i) := fun i ↦ by
    simp [nx, st, seq, Function.iterate_succ_apply']
  have hstep_decomp : ∀ {γ : V → ℤ} {x y : V}, γ ∈ rootStepSet V →
      x ∈ Function.support γ → y ∈ Function.support γ →
      ((Finset.univ.filter fun w ↦ γ w ≠ 0).card = 1 → y = x) →
      ((Finset.univ.filter fun w ↦ γ w ≠ 0).card = 2 → y ≠ x) →
      ((if (Finset.univ.filter fun w ↦ γ w ≠ 0).card = 1 then (2 : ℤ) else 1) • γ) =
        Pi.single x (γ x) + Pi.single y (γ y) := by
    intro γ x y hγ hx hy h1eq h2ne
    rcases hcard_supp_le hγ with hc1 | hc2
    · have hyx : y = x := h1eq hc1
      simp only [hc1, ↓reduceIte, hyx]
      ext z
      by_cases hzx : z = x
      · subst hzx; simp; ring
      · have hz0 : γ z = 0 := by
          by_contra hz_ne
          have hsub : ({z, x} : Finset V) ⊆ Finset.univ.filter fun w ↦ γ w ≠ 0 := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne⟩
            · rw [Finset.mem_singleton.mp hw]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hzx, hc1] at hcard
          omega
        simp [hz0, Pi.single_eq_of_ne hzx]
    · have hyx : y ≠ x := h2ne hc2
      simp only [show (Finset.univ.filter fun w ↦ γ w ≠ 0).card ≠ 1 by omega, ↓reduceIte,
        one_smul]
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [Pi.single_eq_of_ne hyx.symm]
      · by_cases hzy : z = y
        · subst hzy; simp [Pi.single_eq_of_ne hyx]
        · have hz0 : γ z = 0 := by
            by_contra hz_ne
            have hsub : ({z, x, y} : Finset V) ⊆ Finset.univ.filter fun w ↦ γ w ≠ 0 := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;>
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
            have hcard := Finset.card_le_card hsub
            have hz_not : z ∉ ({x, y} : Finset V) := by
              simp [Finset.mem_insert, Finset.mem_singleton, hzx, hzy]
            rw [Finset.card_insert_of_notMem hz_not, Finset.card_pair hyx.symm, hc2] at hcard
            omega
          simp [hzx, hzy, hz0]
  have h_nextQ : ∀ (s : State), s.2 ∈ Function.support (r - q) →
      let qv := nextQ s
      qv.2 ∈ Function.support (r - q) ∧
        ((if (Finset.univ.filter fun w ↦ qv.1.1 w ≠ 0).card = 1 then (2 : ℤ) else 1) • qv.1.1 =
          Pi.single s.2 (qv.1.1 s.2) + Pi.single qv.2 (qv.1.1 qv.2)) := by
    intro s hs
    dsimp only [nextQ]
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    let β := Classical.choose (hstep_r s.2 hs)
    have hβ := Classical.choose_spec (hstep_r s.2 hs)
    let w := Classical.choose (hother hβ.1.1.1 hβ.2)
    have hw := Classical.choose_spec (hother hβ.1.1.1 hβ.2)
    exact ⟨hsupp_dir_sub_r hβ.1.1 hw.1, hstep_decomp hβ.1.1.1 hβ.2 hw.1 hw.2.1 hw.2.2⟩
  have h_nextR : ∀ (qv : {β : V → ℤ // β ∈ feasibleDirStepSet B r q} × V),
      qv.2 ∈ Function.support (r - q) →
      let nxv := nextR qv
      (if (Finset.univ.filter fun w ↦ nxv.1.1 w ≠ 0).card = 1 then (2 : ℤ) else 1) • nxv.1.1 =
        Pi.single qv.2 (nxv.1.1 qv.2) + Pi.single nxv.2 (nxv.1.1 nxv.2) := by
    intro qv hqv
    dsimp only [nextR]
    rw [dite_eq_left_of_eq_true (eq_true hqv)]
    let α := Classical.choose (hstep_q qv.2 hqv)
    have hα := Classical.choose_spec (hstep_q qv.2 hqv)
    let v' := Classical.choose (hother hα.1.1.1 hα.2)
    have hv' := Classical.choose_spec (hother hα.1.1.1 hα.2)
    exact hstep_decomp hα.1.1.1 hα.2 hv'.1 hv'.2.1 hv'.2.2
  have hcancel_pair : ∀ {x : V} {α β : V → ℤ},
      α ∈ dirStepSet q r → β ∈ dirStepSet r q →
      x ∈ Function.support α → x ∈ Function.support β →
      (Pi.single x (β x) : V → ℤ) + (Pi.single x (α x) : V → ℤ) = 0 := by
    intro x α β hα hβ hxα hxβ
    have hα_pos := (mem_dirStepSet_iff_forall_support.mp hα).2 x hxα
    have hβ_pos := (mem_dirStepSet_iff_forall_support.mp hβ).2 x hxβ
    have hα_mem := (mem_rootStepSet_iff.mp hα.1).1 x
    have hβ_mem := (mem_rootStepSet_iff.mp hβ.1).1 x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα_mem hβ_mem
    have hadd0 : β x + α x = 0 := by
      rcases hα_mem with ha | ha | ha <;> rcases hβ_mem with hb | hb | hb
      · rw [ha] at hα_pos; rw [hb] at hβ_pos; nlinarith
      · exact absurd hb hxβ
      · omega
      · exact absurd ha hxα
      · exact absurd ha hxα
      · exact absurd ha hxα
      · omega
      · exact absurd hb hxβ
      · rw [ha] at hα_pos; rw [hb] at hβ_pos; nlinarith
    ext w
    by_cases hw : w = x
    · subst hw; simp [hadd0]
    · simp [Pi.single_eq_of_ne hw]
  let aMult : Fin m → ℤ := fun i ↦
    if (Finset.univ.filter fun w ↦ (nx i).1.1 w ≠ 0).card = 1 then 2 else 1
  let bMult : Fin m → ℤ := fun i ↦
    if (Finset.univ.filter fun w ↦ (nextQ (st i)).1.1 w ≠ 0).card = 1 then 2 else 1
  have h_step_sum : ∀ i : Fin m,
      bMult i • (nextQ (st i)).1.1 + aMult i • (nx i).1.1 =
        Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) +
          Pi.single (nextQ (st i)).2 ((nextQ (st i)).1.1 (nextQ (st i)).2) +
            (Pi.single (nextQ (st i)).2 ((nx i).1.1 (nextQ (st i)).2) +
              Pi.single (nx i).2 ((nx i).1.1 (nx i).2)) := fun i ↦ by
    have hst_supp : (st i).2 ∈ Function.support (r - q) := (hseq_inv (a + i.1)).2.1
    have hq := h_nextQ (st i) hst_supp
    have hr := h_nextR (nextQ (st i)) hq.1
    change (if (Finset.univ.filter fun w ↦ (step (st i)).1.1 w ≠ 0).card = 1
        then (2 : ℤ) else 1) • (step (st i)).1.1 =
      Pi.single (nextQ (st i)).2 ((step (st i)).1.1 (nextQ (st i)).2) +
        Pi.single (step (st i)).2 ((step (st i)).1.1 (step (st i)).2) at hr
    rw [← hnx_eq i] at hr
    exact congrArg₂ (· + ·) hq.2 hr
  have h_cancel_mid : ∀ i : Fin m,
      Pi.single (nextQ (st i)).2 ((nextQ (st i)).1.1 (nextQ (st i)).2) +
        Pi.single (nextQ (st i)).2 ((nx i).1.1 (nextQ (st i)).2) = (0 : V → ℤ) := fun i ↦ by
    have hst_supp : (st i).2 ∈ Function.support (r - q) := (hseq_inv (a + i.1)).2.1
    have hq_supp := (h_nextQ (st i) hst_supp).1
    let qv := nextQ (st i)
    have hβ_supp : qv.2 ∈ Function.support qv.1.1 := by
      dsimp only [qv, nextQ]
      rw [dite_eq_left_of_eq_true (eq_true hst_supp)]
      let β := Classical.choose (hstep_r (st i).2 hst_supp)
      have hβ := Classical.choose_spec (hstep_r (st i).2 hst_supp)
      exact (Classical.choose_spec (hother hβ.1.1.1 hβ.2)).1
    have hα_supp : qv.2 ∈ Function.support (nx i).1.1 := by
      rw [hnx_eq i]
      change qv.2 ∈ Function.support (nextR qv).1.1
      dsimp only [nextR]
      rw [dite_eq_left_of_eq_true (eq_true hq_supp)]
      exact (Classical.choose_spec (hstep_q qv.2 hq_supp)).2
    exact hcancel_pair (hseq_inv (a + i.1 + 1)).2.2.1 qv.1.2.1 hα_supp hβ_supp
  let wrap : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hwrap_inj : Function.Injective wrap := by
    intro i j hij
    have heq : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    have hmod : i.1 % m = j.1 % m := by
      rcases Nat.lt_trichotomy i.1 j.1 with hlt | h_eq | hgt
      · exfalso
        have hj_le : j.1 + 1 ≤ m := j.2
        rcases eq_or_lt_of_le hj_le with hj_eq | hj_lt
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), hj_eq, Nat.mod_self] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), Nat.mod_eq_of_lt hj_lt] at heq; omega
      · simp [h_eq]
      · exfalso
        have hi_le : i.1 + 1 ≤ m := i.2
        rcases eq_or_lt_of_le hi_le with hi_eq | hi_lt
        · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : j.1 + 1 < m)] at heq; omega
        · rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt (by omega : j.1 + 1 < m)] at heq; omega
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
  have hwrap_st : ∀ i : Fin m, st (wrap i) = nx i := fun i ↦ by
    by_cases hi : i.1 + 1 < m
    · have hw : (wrap i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
      simp [st, nx, hw, add_assoc]
    · have hi_eq : i.1 + 1 = m := by omega
      have hw : (wrap i).1 = 0 := by simp [wrap, hi_eq]
      have hst0 : st (wrap i) = seq a := by simp [st, hw]
      have hnxm : nx i = seq (a + m) := by simp [nx, ← hi_eq, add_assoc]
      rw [hst0, hnxm, hper]
  have h_cancel_wrap : ∀ i : Fin m,
      Pi.single (nx i).2 ((nx i).1.1 (nx i).2) +
        Pi.single (st (wrap i)).2 ((nextQ (st (wrap i))).1.1 (st (wrap i)).2) =
          (0 : V → ℤ) := fun i ↦ by
    rw [hwrap_st i]
    have hnx_supp : (nx i).2 ∈ Function.support (r - q) := (hseq_inv (a + i.1 + 1)).2.1
    have hβ_supp : (nx i).2 ∈ Function.support (nextQ (nx i)).1.1 := by
      dsimp only [nextQ]
      rw [dite_eq_left_of_eq_true (eq_true hnx_supp)]
      exact (Classical.choose_spec (hstep_r (nx i).2 hnx_supp)).2
    rw [add_comm]
    exact hcancel_pair (hseq_inv (a + i.1 + 1)).2.2.1 (nextQ (nx i)).1.2.1
      (hseq_inv (a + i.1 + 1)).1 hβ_supp
  have hsum_zero : (∑ i : Fin m, aMult i • (nx i).1.1) +
      (∑ i : Fin m, bMult i • (nextQ (st i)).1.1) = 0 := by
    have htot :
        (∑ i : Fin m, (bMult i • (nextQ (st i)).1.1 + aMult i • (nx i).1.1)) =
          (∑ i : Fin m,
            (Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) +
              Pi.single (nextQ (st i)).2 ((nextQ (st i)).1.1 (nextQ (st i)).2) +
              (Pi.single (nextQ (st i)).2 ((nx i).1.1 (nextQ (st i)).2) +
                Pi.single (nx i).2 ((nx i).1.1 (nx i).2)))) :=
      Finset.sum_congr rfl fun i _ ↦ h_step_sum i
    have hrearg : ∀ i : Fin m,
        (Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) : V → ℤ) +
          Pi.single (nextQ (st i)).2 ((nextQ (st i)).1.1 (nextQ (st i)).2) +
          (Pi.single (nextQ (st i)).2 ((nx i).1.1 (nextQ (st i)).2) +
            Pi.single (nx i).2 ((nx i).1.1 (nx i).2)) =
          (Pi.single (nextQ (st i)).2 ((nextQ (st i)).1.1 (nextQ (st i)).2) +
            Pi.single (nextQ (st i)).2 ((nx i).1.1 (nextQ (st i)).2)) +
            (Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) +
              Pi.single (nx i).2 ((nx i).1.1 (nx i).2)) := fun i ↦ by abel
    simp_rw [hrearg, h_cancel_mid, zero_add] at htot
    have hsplit :
        ∑ i : Fin m, ((Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) : V → ℤ) +
            Pi.single (nx i).2 ((nx i).1.1 (nx i).2)) =
          (∑ i : Fin m, (Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) : V → ℤ)) +
            (∑ i : Fin m, (Pi.single (nx i).2 ((nx i).1.1 (nx i).2) : V → ℤ)) :=
      Finset.sum_add_distrib
    have hshift :
        ∑ i : Fin m, (Pi.single (st i).2 ((nextQ (st i)).1.1 (st i).2) : V → ℤ) =
          ∑ i : Fin m, Pi.single (st (wrap i)).2 ((nextQ (st (wrap i))).1.1 (st (wrap i)).2) :=
      (Equiv.ofBijective wrap ((Fintype.bijective_iff_injective_and_card wrap).mpr
        ⟨hwrap_inj, rfl⟩)).sum_comp
          (fun j : Fin m ↦ (Pi.single (st j).2 ((nextQ (st j)).1.1 (st j).2) : V → ℤ)) |>.symm
    rw [hsplit, hshift, add_comm, ← Finset.sum_add_distrib] at htot
    simp_rw [h_cancel_wrap, Finset.sum_const_zero] at htot
    rw [Finset.sum_add_distrib, add_comm] at htot
    exact htot
  let nA : Fin m → ℕ := fun i ↦ (aMult i).toNat
  let nB : Fin m → ℕ := fun i ↦ (bMult i).toNat
  have hnA_pos : ∀ i : Fin m, 0 < nA i := fun i ↦ by dsimp only [nA, aMult]; split_ifs <;> norm_num
  have hnB_pos : ∀ i : Fin m, 0 < nB i := fun i ↦ by dsimp only [nB, bMult]; split_ifs <;> norm_num
  have hnA_coe : ∀ i : Fin m, (nA i : ℤ) = aMult i := fun i ↦ by
    dsimp only [nA, aMult]; split_ifs <;> norm_num
  have hnB_coe : ∀ i : Fin m, (nB i : ℤ) = bMult i := fun i ↦ by
    dsimp only [nB, bMult]; split_ifs <;> norm_num
  let ιA := Σ i : Fin m, Fin (nA i)
  let ιB := Σ i : Fin m, Fin (nB i)
  let eA : Fin (Fintype.card ιA) ≃ ιA := (Fintype.equivFin ιA).symm
  let eB : Fin (Fintype.card ιB) ≃ ιB := (Fintype.equivFin ιB).symm
  have hk_pos : 0 < Fintype.card ιA :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨0, hm_pos⟩, ⟨0, hnA_pos ⟨0, hm_pos⟩⟩⟩⟩
  have hl_pos : 0 < Fintype.card ιB :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨0, hm_pos⟩, ⟨0, hnB_pos ⟨0, hm_pos⟩⟩⟩⟩
  refine ⟨Fintype.card ιA, Fintype.card ιB,
    fun t ↦ (nx (eA t).1).1.1, fun t ↦ (nextQ (st (eB t).1)).1.1,
    hk_pos, hl_pos, ?_, ?_, ?_⟩
  · intro t; exact (hseq_inv (a + (eA t).1.1 + 1)).2.2
  · intro t; exact (nextQ (st (eB t).1)).1.2
  · have hsumA : (∑ t : Fin (Fintype.card ιA), (nx (eA t).1).1.1) =
        ∑ i : Fin m, aMult i • (nx i).1.1 := by
      calc ∑ t : Fin (Fintype.card ιA), (nx (eA t).1).1.1
          = ∑ x : ιA, (nx x.1).1.1 := Fintype.sum_equiv eA _ _ fun _ ↦ rfl
        _ = ∑ i : Fin m, ∑ _ : Fin (nA i), (nx i).1.1 :=
            Fintype.sum_sigma (f := fun x : ιA ↦ (nx x.1).1.1)
        _ = ∑ i : Fin m, aMult i • (nx i).1.1 :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← hnA_coe i]
              rfl
    have hsumB : (∑ t : Fin (Fintype.card ιB), (nextQ (st (eB t).1)).1.1) =
        ∑ i : Fin m, bMult i • (nextQ (st i)).1.1 := by
      calc ∑ t : Fin (Fintype.card ιB), (nextQ (st (eB t).1)).1.1
          = ∑ x : ιB, (nextQ (st x.1)).1.1 := Fintype.sum_equiv eB _ _ fun _ ↦ rfl
        _ = ∑ i : Fin m, ∑ _ : Fin (nB i), (nextQ (st i)).1.1 :=
            Fintype.sum_sigma (f := fun x : ιB ↦ (nextQ (st x.1)).1.1)
        _ = ∑ i : Fin m, bMult i • (nextQ (st i)).1.1 :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← hnB_coe i]
              rfl
    rw [hsumA, hsumB]
    exact hsum_zero

end ExchangeCycle

end Papers.arxiv_2303_06320
