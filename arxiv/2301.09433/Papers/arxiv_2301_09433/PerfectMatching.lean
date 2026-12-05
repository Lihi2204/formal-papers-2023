module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.ZModIdempotentsAndUnits

import Mathlib.Tactic.Ring

/-!
# Perfect Matching and Matching Number of $Cl_2(\mathbb{Z}_n)$

This module formalizes Theorem 3.2 (and Figures 4–5) of Randhir Singh and S. C. Patekar,
*On the Clean Graph of a Ring* (`arXiv:2301.09433`), proving that whenever $n \neq 0$ has
$k = \#(n.\mathrm{primeFactors}) \ge 2$ distinct prime factors, $Cl_2(\mathbb{Z}_n)$ admits
a perfect matching and has matching number
$$\mu(Cl_2(\mathbb{Z}_n)) = \frac{\phi(n)(2^k - 1)}{2}.$$

## Main declarations

- `Papers.arxiv_2301_09433.perfectMatchingOfFixedPointFreeInvolution`: constructs a
  `SimpleGraph.Subgraph.IsPerfectMatching` from any fixed-point-free adjacent involution on a
  simple graph.
- `Papers.arxiv_2301_09433.exists_isPerfectMatching_nonzeroCleanGraph_zmod`: Theorem 3.2
  (first part), proving `∃ M : (nonzeroCleanGraph (ZMod n)).Subgraph, M.IsPerfectMatching`
  whenever $n \neq 0$ and $2 \le \#(n.\mathrm{primeFactors})$.
- `Papers.arxiv_2301_09433.matchingNumber_nonzeroCleanGraph_zmod`: Theorem 3.2 (second part),
  proving $\mu(Cl_2(\mathbb{Z}_n)) = \phi(n)(2^k - 1) / 2$ and
  $2\mu(Cl_2(\mathbb{Z}_n)) = \phi(n)(2^k - 1)$.

## Source correspondence

- `main.tex`: Section 3 (`Main Result`), Theorem 3.2 and
  Figures 4–5.

## Formalization Notes

- Theorem 3.2 states the hypothesis as $n = \prod_{i=1}^{2^k - 1} p_i^{\alpha_i}$ without
  restricting $k \ge 2$. As shown by the proof's $2^k - 1$ idempotent partition
  $V_1 \sqcup \dots \sqcup V_{2^k - 1}$ and vertex count $\phi(n)(2^k - 1)$, $n$ has $k$
  distinct prime divisors $n = \prod_{i=1}^k p_i^{\alpha_i}$ ($\alpha_i \ge 1$). Moreover, the
  condition $k \ge 2$ is necessary: for $k = 1$ ($n = p_1^{\alpha_1}$), $(1, 1)$ is an isolated
  vertex in $Cl_2(\mathbb{Z}_n)$, so no perfect matching exists (for instance, $Cl_2(\mathbb{Z}_3)$
  has $2$ vertices and $0$ edges, giving $\mu = 0 \neq 1$).
-/

public section

namespace Papers.arxiv_2301_09433

open scoped CleanGraph

section InvolutionAndPairingHelpers

/-- Any fixed-point-free adjacent involution on a simple graph defines a perfect matching. -/
def perfectMatchingOfFixedPointFreeInvolution {V : Type*} (G : SimpleGraph V)
    (σ : V → V) (hinv : ∀ v, σ (σ v) = v) (hadj : ∀ v, G.Adj v (σ v)) :
    G.Subgraph where
  verts := Set.univ
  Adj v w := σ v = w
  adj_sub h := h ▸ hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun v w h ↦ by rw [← h, hinv v]⟩

lemma perfectMatchingOfFixedPointFreeInvolution_isPerfectMatching {V : Type*}
    (G : SimpleGraph V) (σ : V → V) (hinv : ∀ v, σ (σ v) = v) (hadj : ∀ v, G.Adj v (σ v)) :
    (perfectMatchingOfFixedPointFreeInvolution G σ hinv hadj).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨σ v, rfl, fun w (hw : σ v = w) ↦ hw.symm⟩

/-- Every finite type with a fixed-point-free involution `τ` can be enumerated by `Fin (2 * m)`
so that consecutive pairs `(2j, 2j + 1)` are `τ`-partners. -/
lemma exists_pairEquivOfInvolution {α : Type*} [Fintype α]
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x) :
    ∃ (m : ℕ) (e : Fin (2 * m) ≃ α),
      Fintype.card α = 2 * m ∧
      ∀ j : Fin m, e ⟨2 * j.1 + 1, by omega⟩ = τ (e ⟨2 * j.1, by omega⟩) := by
  classical
  let eFin := Fintype.equivFin α
  let A := Finset.univ.filter (fun x : α ↦ eFin x < eFin (τ x))
  let B := Finset.univ.filter (fun x : α ↦ eFin (τ x) < eFin x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    exact lt_asymm hxA hxB
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne_fin : eFin x ≠ eFin (τ x) := fun h ↦ hne x (eFin.injective h).symm
    exact lt_or_gt_of_ne hne_fin
  have hbijAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ τ x) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hinv x] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      have := congrArg τ h
      simpa [hinv] using this
    · intro y hy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨τ y, ?_, hinv y⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hinv y]
      exact hy
  have hcard_tot : Fintype.card α = 2 * A.card := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← hbijAB] at h1
    omega
  let m := A.card
  let eA : Fin m ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let toF : Fin (2 * m) → α := fun i ↦
    if i.1 % 2 = 0 then (eA ⟨i.1 / 2, by omega⟩).1 else τ (eA ⟨i.1 / 2, by omega⟩).1
  have htoF_memA : ∀ (q : Fin m), (eA q).1 ∈ A := fun q ↦ (eA q).2
  have htoF_memB : ∀ (q : Fin m), τ (eA q).1 ∈ B := by
    intro q
    have hq := (Finset.mem_filter.mp (eA q).2).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hinv]
    exact hq
  have hinj : Function.Injective toF := by
    intro i₁ i₂ h
    dsimp [toF] at h
    split_ifs at h with h1 h2 h2
    · have hq : (⟨i₁.1 / 2, by omega⟩ : Fin m) = ⟨i₂.1 / 2, by omega⟩ :=
        eA.injective (Subtype.ext h)
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val hq
      ext; omega
    · exfalso
      have hdisj' := Finset.disjoint_left.mp hdisj (htoF_memA ⟨i₁.1 / 2, by omega⟩)
      rw [h] at hdisj'
      exact hdisj' (htoF_memB ⟨i₂.1 / 2, by omega⟩)
    · exfalso
      have hdisj' := Finset.disjoint_left.mp hdisj (htoF_memA ⟨i₂.1 / 2, by omega⟩)
      rw [← h] at hdisj'
      exact hdisj' (htoF_memB ⟨i₁.1 / 2, by omega⟩)
    · have hτ : (eA ⟨i₁.1 / 2, by omega⟩).1 = (eA ⟨i₂.1 / 2, by omega⟩).1 := by
        have := congrArg τ h
        simpa [hinv] using this
      have hq : (⟨i₁.1 / 2, by omega⟩ : Fin m) = ⟨i₂.1 / 2, by omega⟩ :=
        eA.injective (Subtype.ext hτ)
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val hq
      ext; omega
  have hcard_eq : Fintype.card (Fin (2 * m)) = Fintype.card α := by
    rw [Fintype.card_fin, hcard_tot]
  let e : Fin (2 * m) ≃ α :=
    Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard_eq⟩)
  refine ⟨m, e, hcard_tot, fun j ↦ ?_⟩
  change toF ⟨2 * j.1 + 1, by omega⟩ = τ (toF ⟨2 * j.1, by omega⟩)
  dsimp [toF]
  have hodd : ¬ ((2 * j.1 + 1) % 2 = 0) := by omega
  have heven : (2 * j.1) % 2 = 0 := by omega
  have hdiv1 : (2 * j.1 + 1) / 2 = j.1 := by omega
  have hdiv0 : (2 * j.1) / 2 = j.1 := by omega
  simp only [hodd, ↓reduceIte, heven, hdiv1, hdiv0]

end InvolutionAndPairingHelpers

section IdempotentAndUnitEnumerations

/-- Enumeration of `NonzeroIdempotent (ZMod n)` (`k ≥ 2`) into `Fin (2 * m + 1)` (`1 ≤ m`)
such that `(2j + 1, 2j + 2)` are orthogonal complementary idempotents for all `j : Fin m`. -/
lemma exists_nonzeroIdempotent_pairing {n : ℕ} (hn : n ≠ 0) (hk : 2 ≤ n.primeFactors.card) :
    ∃ (m : ℕ) (idemEnum : Fin (2 * m + 1) ≃ NonzeroIdempotent (ZMod n)),
      1 ≤ m ∧
      2 * m + 1 = 2 ^ n.primeFactors.card - 1 ∧
      ∀ j : Fin m,
        (idemEnum ⟨2 * j.1 + 1, by omega⟩).1 * (idemEnum ⟨2 * j.1 + 2, by omega⟩).1 = 0 := by
  classical
  have _ : NeZero n := ⟨hn⟩
  have h1lt : 1 < n := by
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    by_contra hle1
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hk
  have _ : Fact (1 < n) := ⟨h1lt⟩
  let E := NonzeroIdempotent (ZMod n)
  let e₁ : E := ⟨1, IsIdempotentElem.one, one_ne_zero⟩
  let E' := {e : E // e ≠ e₁}
  have hcardE' : Fintype.card E' = 2 ^ n.primeFactors.card - 2 := by
    have h := Fintype.card_subtype_compl (fun e : E ↦ e = e₁)
    have hcard1 : Fintype.card {e : E // e = e₁} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨e₁, rfl⟩, fun x ↦ Subtype.ext x.2⟩
    rw [card_nonzeroIdempotent_zmod n, hcard1] at h
    omega
  let τ : E' → E' := fun e ↦
    have he1 : e.1.1 ≠ 1 := fun h ↦ e.2 (Subtype.ext h)
    ⟨e.1.complOfNeOne he1, fun h ↦ by
      have h1 : 1 - e.1.1 = 1 := congrArg Subtype.val h
      exact e.1.2.2 (sub_eq_self.mp h1)⟩
  have hτ_inv : ∀ e : E', τ (τ e) = e := by
    intro e
    ext
    simp [τ]
  have hτ_ne : ∀ e : E', τ e ≠ e := by
    intro e h
    have hv : 1 - e.1.1 = e.1.1 := congrArg (fun x ↦ x.1.1) h
    exact idempotent_ne_one_sub e.1.2.1 e.1.2.2 hv.symm
  obtain ⟨m, ePair, hcard_pair, hpair_spec⟩ := exists_pairEquivOfInvolution τ hτ_inv hτ_ne
  have hm1 : 1 ≤ m := by
    have h4 : 4 ≤ 2 ^ n.primeFactors.card := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hk
    omega
  have h2m1 : 2 * m + 1 = 2 ^ n.primeFactors.card - 1 := by
    have h4 : 4 ≤ 2 ^ n.primeFactors.card := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hk
    omega
  let idemEnum : Fin (2 * m + 1) ≃ E :=
    { toFun := fun i ↦ if hi : i.1 = 0 then e₁ else (ePair ⟨i.1 - 1, by omega⟩).1
      invFun := fun e ↦ if he : e = e₁ then ⟨0, by omega⟩
        else ⟨(ePair.symm ⟨e, he⟩).1 + 1, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp [hi, Fin.ext_iff]
        · simp only [hi, ↓reduceDIte]
          have hne1 : (ePair ⟨i.1 - 1, by omega⟩).1 ≠ e₁ := (ePair ⟨i.1 - 1, by omega⟩).2
          simp only [hne1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          ext; dsimp; omega
      right_inv := fun e ↦ by
        by_cases he : e = e₁
        · simp [he]
        · simp only [he, ↓reduceDIte]
          have hne0 : ¬ ((ePair.symm ⟨e, he⟩).1 + 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply] }
  refine ⟨m, idemEnum, hm1, h2m1, fun j ↦ ?_⟩
  have h1 : idemEnum ⟨2 * j.1 + 1, by omega⟩ = (ePair ⟨2 * j.1, by omega⟩).1 := by
    simp [idemEnum]
  have h2 : idemEnum ⟨2 * j.1 + 2, by omega⟩ = (ePair ⟨2 * j.1 + 1, by omega⟩).1 := by
    simp [idemEnum]
  rw [h1, h2, hpair_spec j]
  exact (ePair ⟨2 * j.1, by omega⟩).1.mul_complOfNeOne
    (fun h ↦ (ePair ⟨2 * j.1, by omega⟩).2 (Subtype.ext h))

/-- Enumeration of `(ZMod n)ˣ` (`k ≥ 2`) into `Fin (2 * s + 2 * t)` (`1 ≤ s`) such that
the first `2 * s` entries are self-inverse (`u ^ 2 = 1`) and the remaining `2 * t` entries are
grouped into consecutive inverse pairs `u_{2s + 2b} * u_{2s + 2b + 1} = 1`. -/
lemma exists_zmodUnits_pairing {n : ℕ} (hn : n ≠ 0) (hk : 2 ≤ n.primeFactors.card) :
    ∃ (s t : ℕ) (unitEnum : Fin (2 * s + 2 * t) ≃ (ZMod n)ˣ),
      1 ≤ s ∧
      2 * s + 2 * t = Nat.totient n ∧
      (∀ i : Fin (2 * s + 2 * t), i.1 < 2 * s → (unitEnum i) ^ 2 = 1) ∧
      (∀ b : Fin t,
        unitEnum ⟨2 * s + 2 * b.1, by omega⟩ * unitEnum ⟨2 * s + 2 * b.1 + 1, by omega⟩ = 1) := by
  classical
  have _ : NeZero n := ⟨hn⟩
  let U := (ZMod n)ˣ
  let R := SelfInvUnits (ZMod n)
  let NR := NonSelfInvUnits (ZMod n)
  have hr_even : Even (Fintype.card R) ∧ 2 ≤ Fintype.card R := by
    rw [card_selfInvUnits_zmod n]
    by_cases h2 : 2 ∈ n.primeFactors
    · have herase_card : (n.primeFactors.erase 2).card = n.primeFactors.card - 1 :=
        Finset.card_erase_of_mem h2
      have hge1 : 1 ≤ (n.primeFactors.erase 2).card := by omega
      have hpow2 : 2 ≤ 2 ^ (n.primeFactors.erase 2).card := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n.primeFactors.erase 2).card := Nat.pow_le_pow_right (by omega) hge1
      split_ifs
      · exact ⟨⟨2 ^ ((n.primeFactors.erase 2).card - 1), by
          cases h : (n.primeFactors.erase 2).card with
          | zero => omega
          | succ d => simp [pow_succ', two_mul]⟩, by omega⟩
      · exact ⟨⟨2 ^ (n.primeFactors.erase 2).card, by ring⟩, by omega⟩
      · exact ⟨⟨2 * 2 ^ (n.primeFactors.erase 2).card, by ring⟩, by omega⟩
    · have herase : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
      have hm0 : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
      rw [hm0, herase]
      simp only [zero_le, ↓reduceIte, one_mul]
      have hpow4 : 4 ≤ 2 ^ n.primeFactors.card := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hk
      obtain ⟨d, hd⟩ : ∃ d, n.primeFactors.card = d + 1 := ⟨n.primeFactors.card - 1, by omega⟩
      exact ⟨⟨2 ^ d, by rw [hd, pow_succ', two_mul]⟩, by omega⟩
  obtain ⟨⟨s, hs_eq⟩, hr_ge2⟩ := hr_even
  have hs1 : 1 ≤ s := by omega
  let eR : Fin (2 * s) ≃ R := (Fintype.equivFinOfCardEq (by omega)).symm
  let τNR : NR → NR := fun u ↦ ⟨u.1⁻¹, by rw [inv_pow]; exact inv_ne_one.mpr u.2⟩
  have hτNR_inv : ∀ u : NR, τNR (τNR u) = u := fun u ↦ by ext; simp [τNR]
  have hτNR_ne : ∀ u : NR, τNR u ≠ u := by
    intro u h
    have hv : u.1⁻¹ = u.1 := congrArg Subtype.val h
    apply u.2
    calc
      u.1 ^ 2 = u.1 * u.1 := sq u.1
      _ = u.1 * u.1⁻¹ := by nth_rw 2 [← hv]
      _ = 1 := mul_inv_cancel u.1
  obtain ⟨t, eNR, hNR_card, hNR_spec⟩ := exists_pairEquivOfInvolution τNR hτNR_inv hτNR_ne
  have htot_eq : 2 * s + 2 * t = Nat.totient n := by
    have hR_le : Fintype.card R ≤ Nat.totient n := by
      simpa [U, ZMod.card_units_eq_totient] using Fintype.card_subtype_le (fun u : U ↦ u ^ 2 = 1)
    have hcompl := Fintype.card_subtype_compl (fun u : U ↦ u ^ 2 = 1)
    rw [ZMod.card_units_eq_totient] at hcompl
    change Fintype.card NR = Nat.totient n - Fintype.card R at hcompl
    omega
  let unitEnum : Fin (2 * s + 2 * t) ≃ U :=
    { toFun := fun i ↦ if hi : i.1 < 2 * s then (eR ⟨i.1, hi⟩).1
        else (eNR ⟨i.1 - 2 * s, by omega⟩).1
      invFun := fun u ↦ if hu : u ^ 2 = 1 then ⟨(eR.symm ⟨u, hu⟩).1, by omega⟩
        else ⟨2 * s + (eNR.symm ⟨u, hu⟩).1, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.1 < 2 * s
        · simp only [hi, ↓reduceDIte]
          have hu : (eR ⟨i.1, hi⟩).1 ^ 2 = 1 := (eR ⟨i.1, hi⟩).2
          simp only [hu, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hi, ↓reduceDIte]
          have hu : ¬ ((eNR ⟨i.1 - 2 * s, by omega⟩).1 ^ 2 = 1) :=
            (eNR ⟨i.1 - 2 * s, by omega⟩).2
          simp only [hu, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          ext; dsimp; omega
      right_inv := fun u ↦ by
        by_cases hu : u ^ 2 = 1
        · simp only [hu, ↓reduceDIte]
          have hlt : (eR.symm ⟨u, hu⟩).1 < 2 * s := (eR.symm ⟨u, hu⟩).2
          simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        · simp only [hu, ↓reduceDIte]
          have hnotlt : ¬ (2 * s + (eNR.symm ⟨u, hu⟩).1 < 2 * s) := by omega
          simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta,
            Equiv.apply_symm_apply] }
  refine ⟨s, t, unitEnum, hs1, htot_eq, ?_, ?_⟩
  · intro i hi
    simp [unitEnum, hi, (eR ⟨i.1, hi⟩).2]
  · intro b
    have h1 : unitEnum ⟨2 * s + 2 * b.1, by omega⟩ = (eNR ⟨2 * b.1, by omega⟩).1 := by
      simp [unitEnum]
    have h2 : unitEnum ⟨2 * s + 2 * b.1 + 1, by omega⟩ = (eNR ⟨2 * b.1 + 1, by omega⟩).1 := by
      have hnotlt : ¬ (2 * s + 2 * b.1 + 1 < 2 * s) := by omega
      simp only [unitEnum, Equiv.coe_fn_mk, hnotlt, ↓reduceDIte]
      congr 2
      ext; dsimp; omega
    rw [h1, h2, hNR_spec b]
    exact mul_inv_cancel _

end IdempotentAndUnitEnumerations

section GridMatchingInvolution

/-- The explicit matching involution on the $(2m + 1) \times (2s + 2t)$ vertex grid of
$Cl_2(\mathbb{Z}_n)$ (Figure 5 of `arXiv:2301.09433`). -/
def gridMatchInvolution {m s t : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 * m + 1) × Fin (2 * s + 2 * t)) :
    Fin (2 * m + 1) × Fin (2 * s + 2 * t) :=
  if hrow : p.2.1 < 2 * s then
    if heven : p.2.1 % 2 = 0 then
      if hcol0 : p.1.1 = 0 then (⟨2 * m, by omega⟩, p.2)
      else if hcol_pen : p.1.1 = 2 * m - 1 then
        (⟨2 * m, by omega⟩, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩)
      else if hcol_last : p.1.1 = 2 * m then (⟨0, by omega⟩, p.2)
      else if p.1.1 % 2 = 1 then (⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2)
      else (⟨p.1.1 - 1, by have := p.1.isLt; omega⟩, p.2)
    else
      if hcol_last : p.1.1 = 2 * m then
        (⟨2 * m - 1, by omega⟩, ⟨p.2.1 - 1, by have := p.2.isLt; omega⟩)
      else if p.1.1 % 2 = 0 then (⟨p.1.1 + 1, by have := p.1.isLt; omega⟩, p.2)
      else (⟨p.1.1 - 1, by have := p.1.isLt; omega⟩, p.2)
  else
    if hpar : (p.2.1 - 2 * s) % 2 = 0 then (p.1, ⟨p.2.1 + 1, by have := p.2.isLt; omega⟩)
    else (p.1, ⟨p.2.1 - 1, by have := p.2.isLt; omega⟩)

lemma gridMatchInvolution_involutive {m s t : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 * m + 1) × Fin (2 * s + 2 * t)) :
    gridMatchInvolution hm (gridMatchInvolution hm p) = p := by
  rcases p with ⟨⟨col, hcol⟩, ⟨row, hrow_lt⟩⟩
  by_cases hrow : row < 2 * s
  · by_cases heven : row % 2 = 0
    · by_cases hcol0 : col = 0
      · subst hcol0
        have h1 : ¬ (2 * m = 0) := by omega
        have h2 : ¬ (2 * m = 2 * m - 1) := by omega
        simp [gridMatchInvolution, hrow, heven, h1, h2]
      · by_cases hcol_pen : col = 2 * m - 1
        · subst hcol_pen
          have h1 : ¬ (2 * m - 1 = 0) := by omega
          have h2 : ¬ ((row + 1) % 2 = 0) := by omega
          have h3 : row + 1 < 2 * s := by omega
          simp [gridMatchInvolution, hrow, heven, h1, h2, h3]
        · by_cases hcol_last : col = 2 * m
          · subst hcol_last
            have h1 : ¬ (2 * m = 0) := by omega
            have h2 : ¬ (2 * m = 2 * m - 1) := by omega
            simp [gridMatchInvolution, hrow, heven, h1, h2]
          · by_cases hcol_odd : col % 2 = 1
            · have h2 : ¬ (col + 1 = 2 * m - 1) := by omega
              have h3 : ¬ (col + 1 = 2 * m) := by omega
              have h4 : ¬ ((col + 1) % 2 = 1) := by omega
              simp [gridMatchInvolution, hrow, heven, hcol0, hcol_pen, hcol_last, hcol_odd,
                h2, h3, h4]
            · have h1 : ¬ (col - 1 = 0) := by omega
              have h2 : ¬ (col - 1 = 2 * m - 1) := by omega
              have h3 : ¬ (col - 1 = 2 * m) := by omega
              have h4 : (col - 1) % 2 = 1 := by omega
              simp [gridMatchInvolution, hrow, heven, hcol0, hcol_pen, hcol_last, hcol_odd,
                h1, h2, h3, h4]
              omega
    · by_cases hcol_last : col = 2 * m
      · subst hcol_last
        have h1 : row - 1 < 2 * s := by omega
        have h2 : (row - 1) % 2 = 0 := by omega
        have h3 : ¬ (2 * m - 1 = 0) := by omega
        simp [gridMatchInvolution, hrow, heven, h1, h2, h3]
        omega
      · by_cases hcol_even : col % 2 = 0
        · have h1 : ¬ (col + 1 = 2 * m) := by omega
          have h2 : ¬ ((col + 1) % 2 = 0) := by omega
          simp [gridMatchInvolution, hrow, heven, hcol_last, hcol_even, h1, h2]
        · have h1 : ¬ (col - 1 = 2 * m) := by omega
          have h2 : (col - 1) % 2 = 0 := by omega
          simp [gridMatchInvolution, hrow, heven, hcol_last, hcol_even, h1, h2]
          omega
  · by_cases hpar : (row - 2 * s) % 2 = 0
    · have h1 : ¬ (row + 1 < 2 * s) := by omega
      have h2 : ¬ ((row + 1 - 2 * s) % 2 = 0) := by omega
      simp [gridMatchInvolution, hrow, hpar, h1, h2]
    · have h1 : ¬ (row - 1 < 2 * s) := by omega
      have h2 : (row - 1 - 2 * s) % 2 = 0 := by omega
      simp [gridMatchInvolution, hrow, hpar, h1, h2]
      omega

lemma gridMatchInvolution_ne {m s t : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 * m + 1) × Fin (2 * s + 2 * t)) :
    gridMatchInvolution hm p ≠ p := by
  intro h
  rcases p with ⟨⟨col, hcol⟩, ⟨row, hrow_lt⟩⟩
  have h1 := congrArg (fun x ↦ x.1.1) h
  have h2 := congrArg (fun x ↦ x.2.1) h
  dsimp only [gridMatchInvolution] at h1 h2
  split_ifs at h1 h2 <;> simp only at h1 h2 <;> omega

end GridMatchingInvolution

section MainMatchingTheorem

/-- **Theorem 3.2 (first part)**: whenever $n \neq 0$ has $k = \#(n.\mathrm{primeFactors}) \ge 2$
distinct prime factors, $Cl_2(\mathbb{Z}_n)$ contains a perfect matching. -/
theorem exists_isPerfectMatching_nonzeroCleanGraph_zmod {n : ℕ} (hn : n ≠ 0)
    (hk : 2 ≤ n.primeFactors.card) :
    ∃ M : (nonzeroCleanGraph (ZMod n)).Subgraph, M.IsPerfectMatching := by
  obtain ⟨m, idemEnum, hm1, _, hidem_orth⟩ := exists_nonzeroIdempotent_pairing hn hk
  obtain ⟨s, t, unitEnum, _, _, hunit_self, hunit_inv⟩ := exists_zmodUnits_pairing hn hk
  let φ : Fin (2 * m + 1) × Fin (2 * s + 2 * t) ≃
      NonzeroIdempotent (ZMod n) × (ZMod n)ˣ :=
    idemEnum.prodCongr unitEnum
  let σ : NonzeroIdempotent (ZMod n) × (ZMod n)ˣ → NonzeroIdempotent (ZMod n) × (ZMod n)ˣ :=
    fun v ↦ φ (gridMatchInvolution hm1 (φ.symm v))
  have hσ_inv : ∀ v, σ (σ v) = v := by
    intro v
    simp [σ, gridMatchInvolution_involutive]
  have hσ_adj : ∀ v, (nonzeroCleanGraph (ZMod n)).Adj v (σ v) := by
    intro v
    rw [nonzeroCleanGraph_adj_comm]
    refine ⟨?_, ?_⟩
    · intro h
      have hgrid := φ.injective ((Equiv.apply_symm_apply φ v).trans h)
      exact gridMatchInvolution_ne hm1 (φ.symm v) hgrid.symm
    · generalize hq : φ.symm v = q
      have hv : v = φ q := by rw [← hq, φ.apply_symm_apply]
      rw [hv]
      dsimp only [σ]
      rw [φ.symm_apply_apply]
      rcases q with ⟨⟨col, hcol⟩, ⟨row, hrow_lt⟩⟩
      dsimp only [gridMatchInvolution, φ, Equiv.prodCongr_apply]
      split_ifs with hrow heven hcol0 hcol_pen hcol_last hcol_odd hcol_last' hcol_even' hrow_off
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · left
        have heq1 : (⟨col, hcol⟩ : Fin (2 * m + 1)) = ⟨2 * (m - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        have heq2 : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (m - 1) + 2, by omega⟩ := by
          ext; dsimp; omega
        rw [heq1, heq2]
        exact hidem_orth ⟨m - 1, by omega⟩
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · left
        have heq1 : (⟨col, hcol⟩ : Fin (2 * m + 1)) = ⟨2 * (m - 1) + 2, by omega⟩ := by
          ext; dsimp; omega
        have heq2 : (⟨2 * m - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (m - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [heq1, heq2, mul_comm]
        exact hidem_orth ⟨m - 1, by omega⟩
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · right
        have hu := hunit_self ⟨row, hrow_lt⟩ hrow
        simpa [sq] using hu
      · right
        simp only [Equiv.prodCongr_apply, Prod.map_apply]
        let b : Fin t := ⟨(row - 2 * s) / 2, by omega⟩
        have hr1 : (⟨row, hrow_lt⟩ : Fin (2 * s + 2 * t)) = ⟨2 * s + 2 * b.1, by omega⟩ := by
          ext; dsimp [b]; omega
        have hr2 : (⟨row + 1, by omega⟩ : Fin (2 * s + 2 * t)) =
            ⟨2 * s + 2 * b.1 + 1, by omega⟩ := by
          ext; dsimp [b]; omega
        rw [congrArg unitEnum hr1, congrArg unitEnum hr2]
        exact hunit_inv b
      · right
        simp only [Equiv.prodCongr_apply, Prod.map_apply]
        let b : Fin t := ⟨(row - 2 * s) / 2, by omega⟩
        have hr1 : (⟨row, hrow_lt⟩ : Fin (2 * s + 2 * t)) =
            ⟨2 * s + 2 * b.1 + 1, by omega⟩ := by
          ext; dsimp [b]; omega
        have hr2 : (⟨row - 1, by omega⟩ : Fin (2 * s + 2 * t)) = ⟨2 * s + 2 * b.1, by omega⟩ := by
          ext; dsimp [b]; omega
        rw [congrArg unitEnum hr1, congrArg unitEnum hr2, mul_comm]
        exact hunit_inv b
  exact ⟨perfectMatchingOfFixedPointFreeInvolution _ σ hσ_inv hσ_adj,
    perfectMatchingOfFixedPointFreeInvolution_isPerfectMatching _ σ hσ_inv hσ_adj⟩

/-- **Theorem 3.2 (second part)**: whenever $n \neq 0$ has $k = \#(n.\mathrm{primeFactors}) \ge 2$
distinct prime factors,
$$\mu(Cl_2(\mathbb{Z}_n)) = \frac{\phi(n)(2^k - 1)}{2}$$
and $2 \cdot \mu(Cl_2(\mathbb{Z}_n)) = \phi(n)(2^k - 1)$. -/
theorem matchingNumber_nonzeroCleanGraph_zmod {n : ℕ} (hn : n ≠ 0)
    (hk : 2 ≤ n.primeFactors.card) :
    matchingNumber (nonzeroCleanGraph (ZMod n)) =
      Nat.totient n * (2 ^ n.primeFactors.card - 1) / 2 ∧
    2 * matchingNumber (nonzeroCleanGraph (ZMod n)) =
      Nat.totient n * (2 ^ n.primeFactors.card - 1) := by
  classical
  have _ : NeZero n := ⟨hn⟩
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_nonzeroCleanGraph_zmod hn hk
  have hcard_v : Fintype.card (NonzeroIdempotent (ZMod n) × (ZMod n)ˣ) =
      Nat.totient n * (2 ^ n.primeFactors.card - 1) := by
    rw [Fintype.card_prod, card_nonzeroIdempotent_zmod n, ZMod.card_units_eq_totient, mul_comm]
  have hmatch := (isPerfectMatching_matchingNumber_eq hM).2
  rw [hcard_v] at hmatch
  have heven_tot : Even (Nat.totient n) := by
    have hgt2 : 2 < n := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      by_contra hle2
      have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · simp at hk
      · rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton] at hk
        omega
    exact Nat.totient_even hgt2
  obtain ⟨q, hq⟩ := heven_tot
  refine ⟨hmatch, ?_⟩
  rw [hmatch, hq, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

end MainMatchingTheorem

end Papers.arxiv_2301_09433
