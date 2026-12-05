module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01858.CyclicFamilies

import Mathlib.Tactic.FinCases

/-!
# Higher-Rank Powers, `Cₙ × C_{nᵏ}`, and Odd-Order Abelian `3`-Magic Groups

This module formalizes Propositions 2.14, 2.15, and 2.16 of Danielle Bowerman, Nicholas Fleece,
and Matt Insall, *Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated
Abelian Groups* (`arXiv:2308.01858v1`), together with the primary cyclic decomposition of finite
abelian groups used in the classification theorem.

## Main declarations

* `not_isMagic_three_of_sq_eq_one`, `isMagic_pi_multiplicative_zmod_three_iff`: impossibility of
  `3`-magic abelian groups of exponent `2` and characterization of `3`-magic `Cₙᵏ` for `k ≥ 4`
  (`n ≥ 3`) (Proposition 2.14).
* `c2c8Square`, `isMagic_multiplicative_zmod_two_prod_eight_three`,
  `isMagic_multiplicative_zmod_prod_pow_three_iff`: characterization of `3`-magic `Cₙ × C_{nᵏ}`
  for `k ≥ 3` (`n ≥ 2`) (Proposition 2.15).
* `exists_mulEquiv_pi_primePow`, `piProdTwoHom`, `piProdTwoHom_injective`: nontrivial
  prime-power cyclic decomposition of finite abelian groups and two-factor product embeddings.
* `isMagic_three_of_odd_card`: `3`-magicness of every finite abelian group of odd order `≥ 9`
  (Proposition 2.16).

## Source correspondence

* Proposition 2.14: `not_isMagic_three_of_sq_eq_one`,
  `isMagic_pi_multiplicative_zmod_three_iff`.
* Proposition 2.15: `c2c8Square`,
  `isMagic_multiplicative_zmod_two_prod_eight_three`,
  `isMagic_multiplicative_zmod_prod_pow_three_iff`.
* Proposition 2.16: `isMagic_three_of_odd_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Proposition 2.14: Higher-rank direct powers `Cₙᵏ` (`k ≥ 4`) -/

/-- No abelian group of exponent dividing `2` (`∀ x : G, x ^ 2 = 1`) is `3`-magic. -/
theorem not_isMagic_three_of_sq_eq_one {G : Type*} [CommGroup G] (hG : ∀ x : G, x ^ 2 = 1) :
    ¬ IsMagic G 3 := by
  intro h
  obtain ⟨a, b, hinj⟩ := isMagic_three_iff_exists_injective_centeredAbelianSquare.mp h
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using hG a)
  have heq : centeredAbelianSquare a b 0 0 = centeredAbelianSquare a b 2 2 := by
    simp [ha]
  exact absurd (hinj (a₁ := (0, 0)) (a₂ := (2, 2)) heq) (by decide)

/-- For `n > 0` and `k ≥ 4`, `Fin k → Multiplicative (ZMod n)` is `3`-magic if and only if
`3 ≤ n`. -/
theorem isMagic_pi_multiplicative_zmod_three_iff (n k : ℕ) [NeZero n] (hk : 4 ≤ k) :
    IsMagic (Fin k → Multiplicative (ZMod n)) 3 ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hn0 : n ≠ 0 := NeZero.ne n
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · have hcard : 9 ≤ 1 ^ k := by
        simpa using pow_two_le_card_of_isMagic h
      simp at hcard
    · refine not_isMagic_three_of_sq_eq_one (fun f ↦ ?_) h
      funext i
      have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
      apply Multiplicative.toAdd.injective
      simpa using h2 (f i).toAdd
  · intro hn
    exact ((isMagic_pi_fin_two_multiplicative_zmod_three_iff n).mpr hn).pi_of_le (by omega)

/-! ### Proposition 2.15: `Cₙ × C_{nᵏ}` (`k ≥ 3`) -/

private def c2c8AddCoords (i j : Fin 3) : ZMod 2 × ZMod 8 :=
  match i.val, j.val with
  | 0, 0 => (1, 1)
  | 0, 1 => (0, 5)
  | 0, _ => (1, 2)
  | 1, 0 => (0, 1)
  | 1, 1 => (0, 0)
  | 1, _ => (0, 7)
  | _, 0 => (1, 6)
  | _, 1 => (0, 3)
  | _, _ => (1, 7)

private theorem c2c8AddCoords_injective : Function.Injective (Function.uncurry c2c8AddCoords) := by
  decide

/-- The explicit `3 × 3` centered normalized magic square in
`Multiplicative (ZMod 2) × Multiplicative (ZMod 8)` from Proposition 2.15. -/
def c2c8Square : Matrix (Fin 3) (Fin 3) (Multiplicative (ZMod 2) × Multiplicative (ZMod 8)) :=
  centeredAbelianSquare
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 8))
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (2 : ZMod 8))

private theorem c2c8Square_toAdd (i j : Fin 3) :
    ((c2c8Square i j).1.toAdd, (c2c8Square i j).2.toAdd) = c2c8AddCoords i j := by
  rw [c2c8Square]
  fin_cases i <;> fin_cases j <;>
    simp only [c2c8AddCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      centeredAbelianSquare_zero_zero, centeredAbelianSquare_zero_one,
      centeredAbelianSquare_zero_two, centeredAbelianSquare_one_zero,
      centeredAbelianSquare_one_one, centeredAbelianSquare_one_two,
      centeredAbelianSquare_two_zero, centeredAbelianSquare_two_one,
      centeredAbelianSquare_two_two, Prod.inv_mk, Prod.mk_mul_mk,
      toAdd_inv, toAdd_ofAdd, toAdd_mul] <;>
    decide

/-- `Multiplicative (ZMod 2) × Multiplicative (ZMod 8)` is `3`-magic. -/
theorem isMagic_multiplicative_zmod_two_prod_eight_three :
    IsMagic (Multiplicative (ZMod 2) × Multiplicative (ZMod 8)) 3 := by
  refine (isMagic_def _ 3).mpr
    ⟨c2c8Square, ((isMagicSquareWith_centeredAbelianSquare_iff _ _).mpr ?_).isMagicSquare⟩
  intro p q hpq
  apply c2c8AddCoords_injective
  simp only [Function.uncurry, ← c2c8Square_toAdd]
  exact Prod.ext (congrArg (fun z ↦ z.1.toAdd) hpq) (congrArg (fun z ↦ z.2.toAdd) hpq)

/-- For `n > 0` and `k ≥ 3`, `Multiplicative (ZMod n) × Multiplicative (ZMod (n ^ k))` is
`3`-magic if and only if `2 ≤ n`. -/
theorem isMagic_multiplicative_zmod_prod_pow_three_iff (n k : ℕ) [NeZero n] (hk : 3 ≤ k) :
    IsMagic (Multiplicative (ZMod n) × Multiplicative (ZMod (n ^ k))) 3 ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hn0 : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    have hcard : 9 ≤ 1 * 1 ^ k := by
      simpa [Nat.card_prod] using pow_two_le_card_of_isMagic h
    simp at hcard
  · intro hn
    by_cases hn3 : 3 ≤ n
    · have h9 : 9 ≤ n ^ 2 := by nlinarith
      have hnk : n ^ 2 ≤ n ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact ((isMagic_multiplicative_zmod_three_iff (n ^ k)).mpr (le_trans h9 hnk)).prod_right
    · have hn2 : n = 2 := by omega
      subst hn2
      have hne_pow : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
      have hdvd : 8 ∣ 2 ^ k := by
        rw [show 8 = 2 ^ 3 by norm_num]
        exact Nat.pow_dvd_pow 2 hk
      let φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 8) →*
          Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ k)) :=
        MonoidHom.prodMap (MonoidHom.id _)
          (AddMonoidHom.toMultiplicative (zmodAddHomOfDvd hdvd))
      exact isMagic_multiplicative_zmod_two_prod_eight_three.of_injective_monoidHom φ
        (Prod.map_injective.mpr ⟨Function.injective_id, zmodAddHomOfDvd_injective hdvd⟩)

/-! ### Prime-power decomposition and Proposition 2.16: Odd-order abelian groups -/

/-- Every finite abelian group `G` is multiplicatively equivalent to a finite product of
nontrivial prime-power cyclic groups `Multiplicative (ZMod (p i ^ e i))` with `p i` prime and
`1 ≤ e i`. -/
theorem exists_mulEquiv_pi_primePow (G : Type*) [CommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ),
      (∀ i, 1 ≤ e i) ∧
      Nonempty (G ≃* ∀ i : ι, Multiplicative (ZMod (p i ^ e i))) := by
  classical
  obtain ⟨ι₀, hι₀, p₀, hp₀, e₀, ⟨eAdd⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let ι := {i : ι₀ // e₀ i ≠ 0}
  let eSub : (∀ i : ι₀, ZMod (p₀ i ^ e₀ i)) ≃+ (∀ j : ι, ZMod (p₀ j.1 ^ e₀ j.1)) :=
    { toFun := fun f j ↦ f j.1
      invFun := fun g i ↦ if h : e₀ i = 0 then 0 else g ⟨i, h⟩
      left_inv := fun f ↦ by
        ext i
        dsimp
        split_ifs with h
        · have : Subsingleton (ZMod (p₀ i ^ e₀ i)) :=
            ZMod.subsingleton_iff.mpr (by simp [h])
          exact Subsingleton.elim _ _
        · rfl
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩
        simp [hi]
      map_add' := fun _ _ ↦ rfl }
  refine ⟨ι, inferInstance, fun j ↦ p₀ j.1, fun j ↦ hp₀ j.1, fun j ↦ e₀ j.1,
    fun j ↦ Nat.one_le_iff_ne_zero.mpr j.2, ⟨?_⟩⟩
  exact MulEquiv.toAdditive.symm
    (eAdd.trans ((DirectSum.addEquivProd _).trans
      (eSub.trans (MulEquiv.piMultiplicative _).toAdditiveRight)))

private theorem coprime_finset_prod {ι : Type*} (s : Finset ι) (x : ℕ) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime x (f i)) :
    Nat.Coprime x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_right
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem finset_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (m : ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) :
    (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ m := ih
      (fun i hi j hj hij ↦
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_prod : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      coprime_finset_prod s (f a) f fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h_eq ↦ ha (h_eq ▸ hi))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

private theorem isCyclic_pi_multiplicative_zmod_of_coprime {ι : Type*} [Finite ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (hcop : Pairwise (fun i j ↦ Nat.Coprime (n i) (n j))) :
    IsCyclic (∀ i : ι, Multiplicative (ZMod (n i))) := by
  cases nonempty_fintype ι
  classical
  have hne : ∀ i, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  let g : ∀ i : ι, Multiplicative (ZMod (n i)) := fun i ↦ Multiplicative.ofAdd 1
  have hcard : Nat.card (∀ i : ι, Multiplicative (ZMod (n i))) = ∏ i : ι, n i := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod (n i))), Nat.card_zmod]
  have hdvd : (∏ i : ι, n i) ∣ orderOf g := by
    refine finset_prod_dvd_of_pairwise_coprime Finset.univ n (orderOf g)
      (fun i _ j _ hij ↦ hcop hij) (fun i _ ↦ ?_)
    have hgi : (g i) ^ orderOf g = 1 := by
      have := congrFun (pow_orderOf_eq_one g) i
      simpa using this
    have hord_dvd : orderOf (g i) ∣ orderOf g := orderOf_dvd_of_pow_eq_one hgi
    have hord_eq : orderOf (g i) = n i := by
      have hgen : ∀ y : Multiplicative (ZMod (n i)), y ∈ Subgroup.zpowers (g i) := by
        intro y
        refine ⟨(y.toAdd.val : ℤ), ?_⟩
        dsimp
        rw [zpow_natCast]
        apply Multiplicative.toAdd.injective
        simp [g]
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen,
        Nat.card_congr (Multiplicative.toAdd (α := ZMod (n i))), Nat.card_zmod]
    rwa [← hord_eq]
  have hpos : 0 < Nat.card (∀ i : ι, Multiplicative (ZMod (n i))) := by
    rw [hcard]
    exact Finset.prod_pos fun i _ ↦ hn i
  have hle1 : Nat.card (∀ i : ι, Multiplicative (ZMod (n i))) ≤ orderOf g := by
    rw [hcard]
    exact Nat.le_of_dvd (orderOf_pos g) hdvd
  have hle2 : orderOf g ≤ Nat.card (∀ i : ι, Multiplicative (ZMod (n i))) := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_le_card_univ
  exact isCyclic_of_orderOf_eq_card g (le_antisymm hle2 hle1)

/-- Embeds `G i₁ × G i₂` injectively into `∀ i : ι, G i` at two distinct indices `i₁ ≠ i₂`. -/
def piProdTwoHom {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Monoid (G i)]
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    G i₁ × G i₂ →* ∀ i : ι, G i where
  toFun p i := if h₁ : i = i₁ then h₁ ▸ p.1 else if h₂ : i = i₂ then h₂ ▸ p.2 else 1
  map_one' := by
    ext i
    dsimp
    split_ifs with h₁ h₂
    · subst h₁
      rfl
    · subst h₂
      rfl
    · rfl
  map_mul' p q := by
    ext i
    dsimp
    split_ifs with h₁ h₂
    · subst h₁
      rfl
    · subst h₂
      rfl
    · simp

theorem piProdTwoHom_injective {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Monoid (G i)]
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    Function.Injective (piProdTwoHom G hne) := by
  intro p q hpq
  have h1 : p.1 = q.1 := by
    have := congrFun hpq i₁
    simpa [piProdTwoHom] using this
  have h2 : p.2 = q.2 := by
    have := congrFun hpq i₂
    simpa [piProdTwoHom, hne.symm] using this
  exact Prod.ext h1 h2

/-- Every finite abelian group of odd order `≥ 9` is `3`-magic. -/
theorem isMagic_three_of_odd_card {G : Type*} [CommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) (hcard : 9 ≤ Nat.card G) :
    IsMagic G 3 := by
  classical
  by_cases hcyc : IsCyclic G
  · exact isMagic_three_iff_nine_le_card_of_isCyclic.mpr hcard
  · obtain ⟨ι, hι, p, hp, e, he, ⟨ψ⟩⟩ := exists_mulEquiv_pi_primePow G
    have hnot_inj : ¬ Function.Injective p := by
      intro hinj
      have hcop : Pairwise (fun i j ↦ Nat.Coprime (p i ^ e i) (p j ^ e j)) := by
        intro i j hij
        exact Nat.coprime_pow_primes (e i) (e j) (hp i) (hp j) (fun hp_eq ↦ hij (hinj hp_eq))
      have hcyc_pi : IsCyclic (∀ i : ι, Multiplicative (ZMod (p i ^ e i))) :=
        isCyclic_pi_multiplicative_zmod_of_coprime (fun i ↦ p i ^ e i)
          (fun i ↦ pow_pos (hp i).pos _) hcop
      exact hcyc (ψ.isCyclic.mpr hcyc_pi)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i₁, i₂, hp_eq, hne⟩ := hnot_inj
    have hq_prime : (p i₁).Prime := hp i₁
    have hcard_eq : Nat.card G = ∏ i : ι, p i ^ e i := by
      rw [Nat.card_congr ψ.toEquiv, Nat.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
      rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod (p i ^ e i))), Nat.card_zmod]
    have hq_dvd : p i₁ ∣ Nat.card G := by
      rw [hcard_eq]
      have hdvd1 : p i₁ ∣ p i₁ ^ e i₁ := dvd_pow_self (p i₁) (by have := he i₁; omega)
      exact hdvd1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₁))
    have hq_ne2 : p i₁ ≠ 2 := by
      intro hq2
      rw [hq2] at hq_dvd
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hq_dvd)
    have hq3 : 3 ≤ p i₁ := by
      have := hq_prime.two_le
      omega
    have hne_q : NeZero (p i₁) := ⟨hq_prime.ne_zero⟩
    have hq_magic : IsMagic (Multiplicative (ZMod (p i₁)) × Multiplicative (ZMod (p i₁))) 3 :=
      (isMagic_prod_self_multiplicative_zmod_three_iff (p i₁)).mpr hq3
    have hne1 : NeZero (p i₁ ^ e i₁) := ⟨pow_ne_zero _ hq_prime.ne_zero⟩
    have hne2 : NeZero (p i₂ ^ e i₂) := ⟨pow_ne_zero _ (hp i₂).ne_zero⟩
    have hdvd1 : p i₁ ∣ p i₁ ^ e i₁ := dvd_pow_self (p i₁) (by have := he i₁; omega)
    have hdvd2 : p i₁ ∣ p i₂ ^ e i₂ := by
      rw [← hp_eq]
      exact dvd_pow_self (p i₁) (by have := he i₂; omega)
    let φ₁ : Multiplicative (ZMod (p i₁)) →* Multiplicative (ZMod (p i₁ ^ e i₁)) :=
      AddMonoidHom.toMultiplicative (zmodAddHomOfDvd hdvd1)
    let φ₂ : Multiplicative (ZMod (p i₁)) →* Multiplicative (ZMod (p i₂ ^ e i₂)) :=
      AddMonoidHom.toMultiplicative (zmodAddHomOfDvd hdvd2)
    let φ : Multiplicative (ZMod (p i₁)) × Multiplicative (ZMod (p i₁)) →* G :=
      ψ.symm.toMonoidHom.comp
        ((piProdTwoHom (fun i ↦ Multiplicative (ZMod (p i ^ e i))) hne).comp
          (MonoidHom.prodMap φ₁ φ₂))
    refine hq_magic.of_injective_monoidHom φ ?_
    exact ψ.symm.injective.comp
      ((piProdTwoHom_injective _ hne).comp
        (Prod.map_injective.mpr ⟨zmodAddHomOfDvd_injective hdvd1, zmodAddHomOfDvd_injective hdvd2⟩))

end Papers.arxiv_2308_01858

end
