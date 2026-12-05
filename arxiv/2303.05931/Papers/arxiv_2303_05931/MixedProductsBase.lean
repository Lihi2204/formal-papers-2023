module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05931.Defs

/-!
# Ideal Lattice, Combinatorial Twin Quotient, and Diameter Bound for Mixed Products

This module constructs the ideal-lattice isomorphism, prime-sum characterization, combinatorial
twin-class quotient `MixedCode n m k`, representative decoding, and diameter bound `≤ 2` for
three-block mixed direct products
`MixedRing R₁ R₂ F := (∀ i : Fin n, R₁ i) × (∀ j : Fin m, R₂ j) × (∀ t : Fin k, F t)`.
-/

namespace Papers.arxiv_2303_05931

public section

open SimpleGraph

/-! ### Ideals and prime ideals in binary and three-block direct products -/

section ProdIdeals

private def prodIdealFst (A B : Type*) [CommRing A] [CommRing B] (I : Ideal (A × B)) : Ideal A where
  carrier := {a : A | (a, (0 : B)) ∈ I}
  add_mem' {a₁ a₂} h₁ h₂ := by
    change (a₁ + a₂, (0 : B)) ∈ I
    have heq : (a₁ + a₂, (0 : B)) = (a₁, 0) + (a₂, 0) := by ext <;> simp
    rw [heq]
    exact I.add_mem h₁ h₂
  zero_mem' := I.zero_mem
  smul_mem' r a ha := by
    change (r * a, (0 : B)) ∈ I
    have heq : (r * a, (0 : B)) = (r, 0) * (a, 0) := by ext <;> simp
    rw [heq]
    exact I.mul_mem_left (r, 0) ha

private def prodIdealSnd (A B : Type*) [CommRing A] [CommRing B] (I : Ideal (A × B)) : Ideal B where
  carrier := {b : B | ((0 : A), b) ∈ I}
  add_mem' {b₁ b₂} h₁ h₂ := by
    change ((0 : A), b₁ + b₂) ∈ I
    have heq : ((0 : A), b₁ + b₂) = (0, b₁) + (0, b₂) := by ext <;> simp
    rw [heq]
    exact I.add_mem h₁ h₂
  zero_mem' := I.zero_mem
  smul_mem' r b hb := by
    change ((0 : A), r * b) ∈ I
    have heq : ((0 : A), r * b) = (0, r) * (0, b) := by ext <;> simp
    rw [heq]
    exact I.mul_mem_left (0, r) hb

private def prodIdealMk (A B : Type*) [CommRing A] [CommRing B]
    (IJ : Ideal A × Ideal B) : Ideal (A × B) where
  carrier := {p : A × B | p.1 ∈ IJ.1 ∧ p.2 ∈ IJ.2}
  add_mem' h₁ h₂ := ⟨IJ.1.add_mem h₁.1 h₂.1, IJ.2.add_mem h₁.2 h₂.2⟩
  zero_mem' := ⟨IJ.1.zero_mem, IJ.2.zero_mem⟩
  smul_mem' r _ h := ⟨IJ.1.mul_mem_left r.1 h.1, IJ.2.mul_mem_left r.2 h.2⟩

/-- Order isomorphism between `Ideal (A × B)` and `Ideal A × Ideal B`. -/
def prodIdealEquiv (A B : Type*) [CommRing A] [CommRing B] :
    Ideal (A × B) ≃o Ideal A × Ideal B where
  toFun I := (prodIdealFst A B I, prodIdealSnd A B I)
  invFun := prodIdealMk A B
  left_inv I := by
    ext ⟨a, b⟩
    change ((a, (0 : B)) ∈ I ∧ ((0 : A), b) ∈ I) ↔ (a, b) ∈ I
    constructor
    · rintro ⟨ha, hb⟩
      have heq : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [heq]
      exact I.add_mem ha hb
    · intro hp
      refine ⟨?_, ?_⟩
      · have heq : (a, (0 : B)) = (1, 0) * (a, b) := by ext <;> simp
        rw [heq]
        exact I.mul_mem_left (1, 0) hp
      · have heq : ((0 : A), b) = (0, 1) * (a, b) := by ext <;> simp
        rw [heq]
        exact I.mul_mem_left (0, 1) hp
  right_inv := fun ⟨I₁, I₂⟩ ↦ by
    ext x <;> simp [prodIdealFst, prodIdealSnd, prodIdealMk]
  map_rel_iff' {I J} := by
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨a, b⟩ hp
      have ha : (a, (0 : B)) ∈ I := by
        have heq : (a, (0 : B)) = (1, 0) * (a, b) := by ext <;> simp
        rw [heq]
        exact I.mul_mem_left (1, 0) hp
      have hb : ((0 : A), b) ∈ I := by
        have heq : ((0 : A), b) = (0, 1) * (a, b) := by ext <;> simp
        rw [heq]
        exact I.mul_mem_left (0, 1) hp
      have heq : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [heq]
      exact J.add_mem (h₁ ha) (h₂ hb)
    · intro h
      exact ⟨fun x hx ↦ h hx, fun y hy ↦ h hy⟩

private lemma orderIso_eq_top_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    [OrderTop α] [OrderTop β] (e : α ≃o β) {x : α} :
    e x = ⊤ ↔ x = ⊤ :=
  ⟨fun h ↦ e.injective (h.trans (map_top e).symm), fun h ↦ h ▸ map_top e⟩

/-- Characterization of prime ideals in a binary product `A × B`. -/
theorem prodIdeal_isPrime_iff {A B : Type*} [CommRing A] [CommRing B] {I : Ideal (A × B)} :
    I.IsPrime ↔
      ((prodIdealEquiv A B I).1.IsPrime ∧ (prodIdealEquiv A B I).2 = ⊤) ∨
        ((prodIdealEquiv A B I).1 = ⊤ ∧ (prodIdealEquiv A B I).2.IsPrime) := by
  constructor
  · intro hI
    have hmul : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ I := by
      have hz : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by ext <;> simp
      rw [hz]
      exact I.zero_mem
    rcases hI.mem_or_mem hmul with h10 | h01
    · right
      have htop₁ : (prodIdealEquiv A B I).1 = ⊤ := (Ideal.eq_top_iff_one _).mpr h10
      refine ⟨htop₁, ?_⟩
      refine ⟨fun htop₂ ↦ hI.ne_top ?_, fun {b₁ b₂} hb ↦ ?_⟩
      · apply (prodIdealEquiv A B).injective
        rw [map_top (prodIdealEquiv A B)]
        exact Prod.ext htop₁ htop₂
      · have hprod : ((0 : A), b₁) * ((0 : A), b₂) ∈ I := by
          have heq : ((0 : A), b₁) * ((0 : A), b₂) = (0, b₁ * b₂) := by ext <;> simp
          rw [heq]
          exact hb
        exact hI.mem_or_mem hprod
    · left
      have htop₂ : (prodIdealEquiv A B I).2 = ⊤ := (Ideal.eq_top_iff_one _).mpr h01
      refine ⟨?_, htop₂⟩
      refine ⟨fun htop₁ ↦ hI.ne_top ?_, fun {a₁ a₂} ha ↦ ?_⟩
      · apply (prodIdealEquiv A B).injective
        rw [map_top (prodIdealEquiv A B)]
        exact Prod.ext htop₁ htop₂
      · have hprod : (a₁, (0 : B)) * (a₂, (0 : B)) ∈ I := by
          have heq : (a₁, (0 : B)) * (a₂, (0 : B)) = (a₁ * a₂, 0) := by ext <;> simp
          rw [heq]
          exact ha
        exact hI.mem_or_mem hprod
  · rintro (⟨hp₁, htop₂⟩ | ⟨htop₁, hp₂⟩)
    · have hcomap : I = Ideal.comap (RingHom.fst A B) (prodIdealEquiv A B I).1 := by
        ext ⟨a, b⟩
        have hmem : (a, b) ∈ I ↔
            a ∈ (prodIdealEquiv A B I).1 ∧ b ∈ (prodIdealEquiv A B I).2 := by
          conv_lhs => rw [← (prodIdealEquiv A B).symm_apply_apply I]
          rfl
        rw [hmem, htop₂]
        simp [Ideal.mem_comap]
      rw [hcomap]
      exact Ideal.comap_isPrime (RingHom.fst A B) _
    · have hcomap : I = Ideal.comap (RingHom.snd A B) (prodIdealEquiv A B I).2 := by
        ext ⟨a, b⟩
        have hmem : (a, b) ∈ I ↔
            a ∈ (prodIdealEquiv A B I).1 ∧ b ∈ (prodIdealEquiv A B I).2 := by
          conv_lhs => rw [← (prodIdealEquiv A B).symm_apply_apply I]
          rfl
        rw [hmem, htop₁]
        simp [Ideal.mem_comap]
      rw [hcomap]
      exact Ideal.comap_isPrime (RingHom.snd A B) _

/-- Ring isomorphism between binary products induced by factor ring isomorphisms. -/
def prodRingEquivCongr {A₁ A₂ B₁ B₂ : Type*} [CommRing A₁] [CommRing A₂]
    [CommRing B₁] [CommRing B₂] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂) :
    A₁ × B₁ ≃+* A₂ × B₂ where
  toFun p := (eA p.1, eB p.2)
  invFun p := (eA.symm p.1, eB.symm p.2)
  left_inv p := Prod.ext (eA.symm_apply_apply p.1) (eB.symm_apply_apply p.2)
  right_inv p := Prod.ext (eA.apply_symm_apply p.1) (eB.apply_symm_apply p.2)
  map_mul' p q := Prod.ext (eA.map_mul p.1 q.1) (eB.map_mul p.2 q.2)
  map_add' p q := Prod.ext (eA.map_add p.1 q.1) (eB.map_add p.2 q.2)

/-- Canonical three-block mixed product ring
`(∀ i : Fin n, R₁ i) × (∀ j : Fin m, R₂ j) × (∀ t : Fin k, F t)`. -/
abbrev MixedRing {n m k : ℕ} (R₁ : Fin n → Type*) (R₂ : Fin m → Type*) (F : Fin k → Type*) :
    Type _ :=
  (∀ i : Fin n, R₁ i) × (∀ j : Fin m, R₂ j) × (∀ t : Fin k, F t)

/-- Order isomorphism between ideals of `MixedRing R₁ R₂ F` and triples of factor-ideal tuples. -/
def mixedIdealEquiv {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, CommRing (F t)] :
    Ideal (MixedRing R₁ R₂ F) ≃o
      (∀ i, Ideal (R₁ i)) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)) where
  toFun I :=
    let p := prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t)) I
    let q := prodIdealEquiv (∀ j, R₂ j) (∀ t, F t) p.2
    (piIdealEquiv R₁ p.1, piIdealEquiv R₂ q.1, piIdealEquiv F q.2)
  invFun f :=
    (prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t))).symm
      ((piIdealEquiv R₁).symm f.1,
        (prodIdealEquiv (∀ j, R₂ j) (∀ t, F t)).symm
          ((piIdealEquiv R₂).symm f.2.1, (piIdealEquiv F).symm f.2.2))
  left_inv I := by simp
  right_inv := fun ⟨f₁, f₂, f₃⟩ ↦ by simp
  map_rel_iff' {I J} := by
    let pI := prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t)) I
    let pJ := prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t)) J
    let qI := prodIdealEquiv (∀ j, R₂ j) (∀ t, F t) pI.2
    let qJ := prodIdealEquiv (∀ j, R₂ j) (∀ t, F t) pJ.2
    change (piIdealEquiv R₁ pI.1 ≤ piIdealEquiv R₁ pJ.1 ∧
      piIdealEquiv R₂ qI.1 ≤ piIdealEquiv R₂ qJ.1 ∧
      piIdealEquiv F qI.2 ≤ piIdealEquiv F qJ.2) ↔ I ≤ J
    rw [(piIdealEquiv R₁).map_rel_iff, (piIdealEquiv R₂).map_rel_iff, (piIdealEquiv F).map_rel_iff]
    have hq : (qI.1 ≤ qJ.1 ∧ qI.2 ≤ qJ.2) ↔ pI.2 ≤ pJ.2 :=
      (prodIdealEquiv (∀ j, R₂ j) (∀ t, F t)).map_rel_iff
    rw [hq]
    exact (prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t))).map_rel_iff

/-- Characterization of prime ideals in `MixedRing R₁ R₂ F`. -/
theorem mixedIdeal_isPrime_iff {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, CommRing (F t)]
    {I : Ideal (MixedRing R₁ R₂ F)} :
    I.IsPrime ↔
      let f := mixedIdealEquiv R₁ R₂ F I
      ((∃ i : Fin n, (f.1 i).IsPrime ∧ ∀ i', i' ≠ i → f.1 i' = ⊤) ∧ f.2.1 = ⊤ ∧ f.2.2 = ⊤) ∨
      (f.1 = ⊤ ∧ (∃ j : Fin m, (f.2.1 j).IsPrime ∧ ∀ j', j' ≠ j → f.2.1 j' = ⊤) ∧ f.2.2 = ⊤) ∨
      (f.1 = ⊤ ∧ f.2.1 = ⊤ ∧ (∃ t : Fin k, (f.2.2 t).IsPrime ∧ ∀ t', t' ≠ t → f.2.2 t' = ⊤)) := by
  let p := prodIdealEquiv (∀ i, R₁ i) ((∀ j, R₂ j) × (∀ t, F t)) I
  let q := prodIdealEquiv (∀ j, R₂ j) (∀ t, F t) p.2
  have hf : mixedIdealEquiv R₁ R₂ F I =
      (piIdealEquiv R₁ p.1, piIdealEquiv R₂ q.1, piIdealEquiv F q.2) := rfl
  rw [hf]
  dsimp only
  rw [prodIdeal_isPrime_iff]
  change (p.1.IsPrime ∧ p.2 = ⊤) ∨ (p.1 = ⊤ ∧ p.2.IsPrime) ↔ _
  rw [prodIdeal_isPrime_iff]
  change (p.1.IsPrime ∧ p.2 = ⊤) ∨
    (p.1 = ⊤ ∧ ((q.1.IsPrime ∧ q.2 = ⊤) ∨ (q.1 = ⊤ ∧ q.2.IsPrime))) ↔ _
  have hp2 : p.2 = ⊤ ↔ q.1 = ⊤ ∧ q.2 = ⊤ := by
    rw [← orderIso_eq_top_iff (prodIdealEquiv (∀ j, R₂ j) (∀ t, F t))]
    exact Prod.ext_iff
  rw [hp2, piIdeal_isPrime_iff, piIdeal_isPrime_iff, piIdeal_isPrime_iff,
    ← orderIso_eq_top_iff (piIdealEquiv R₁),
    ← orderIso_eq_top_iff (piIdealEquiv R₂),
    ← orderIso_eq_top_iff (piIdealEquiv F), and_or_left, ← and_assoc]

end ProdIdeals

/-! ### Combinatorial twin-class quotient `MixedCode` and pigeonhole tool -/

section CombinatorialModel

/-- General diameter-2 pigeonhole bound: if `U` and `W₀` are disjoint finite vertex sets,
every `w ∈ W₀` and `x ∈ U` satisfy `G.edist w x ≤ 2`, and `W₀` resolves all pairs in `U`,
then `U.card ≤ 2 ^ W₀.card`. -/
theorem card_le_two_pow_of_resolves_on {V : Type*}
    (G : SimpleGraph V) {U W₀ : Finset V}
    (hdisj : Disjoint U W₀)
    (hd : ∀ w ∈ W₀, ∀ x ∈ U, G.edist w x ≤ 2)
    (hres : ∀ x ∈ U, ∀ y ∈ U, (∀ w ∈ W₀, G.edist w x = G.edist w y) → x = y) :
    U.card ≤ 2 ^ W₀.card := by
  classical
  let φ : {x // x ∈ U} → ({w // w ∈ W₀} → Bool) := fun x w ↦
    decide (G.edist w.1 x.1 = 1)
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    refine hres x.1 x.2 y.1 y.2 fun w hw ↦ ?_
    have hbool : decide (G.edist w x.1 = 1) = decide (G.edist w y.1 = 1) :=
      congrFun hxy ⟨w, hw⟩
    have hwx : w ≠ x.1 := fun h ↦ Finset.disjoint_left.mp hdisj x.2 (h ▸ hw)
    have hwy : w ≠ y.1 := fun h ↦ Finset.disjoint_left.mp hdisj y.2 (h ▸ hw)
    by_cases hx1 : G.edist w x.1 = 1
    · have hy1 : G.edist w y.1 = 1 := by simpa [hx1] using hbool.symm
      rw [hx1, hy1]
    · have hy1 : G.edist w y.1 ≠ 1 := by simpa [hx1] using hbool.symm
      have hx2 : G.edist w x.1 = 2 :=
        edist_eq_two_of_not_adj G hwx (fun h ↦ hx1 ((edist_eq_one_iff_adj G).mpr h))
          (hd w hw x.1 x.2)
      have hy2 : G.edist w y.1 = 2 :=
        edist_eq_two_of_not_adj G hwy (fun h ↦ hy1 ((edist_eq_one_iff_adj G).mpr h))
          (hd w hw y.1 y.2)
      rw [hx2, hy2]
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa [Fintype.card_coe, Fintype.card_fun] using hcard

/-- Three-block combinatorial class code `(Fin n → Fin 3) × (Fin m → Fin 3) × (Fin k → Bool)`. -/
abbrev MixedCode (n m k : ℕ) : Type :=
  (Fin n → Fin 3) × (Fin m → Fin 3) × (Fin k → Bool)

/-- The all-zero code in `MixedCode n m k`. -/
@[expose] def botMixedCode (n m k : ℕ) : MixedCode n m k :=
  (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ false)

/-- The all-top code in `MixedCode n m k`. -/
@[expose] def topMixedCode (n m k : ℕ) : MixedCode n m k :=
  (fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ true)

/-- Combinatorial characterization of a prime ideal sum between two class codes in
`MixedCode n m k`. -/
@[expose] def codePrimeSum {n m k : ℕ} (c d : MixedCode n m k) : Prop :=
  ((∃ i : Fin n, max (c.1 i) (d.1 i) = 1 ∧ ∀ i', i' ≠ i → max (c.1 i') (d.1 i') = 2) ∧
    (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
    (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
  ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
    (∃ j : Fin m, max (c.2.1 j) (d.2.1 j) = 1 ∧ ∀ j', j' ≠ j → max (c.2.1 j') (d.2.1 j') = 2) ∧
    (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
  ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
    (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
    (∃ t : Fin k, (c.2.2 t = false ∧ d.2.2 t = false) ∧
      ∀ t', t' ≠ t → (c.2.2 t' || d.2.2 t') = true))

/-- Definitional expansion of `codePrimeSum`. -/
theorem codePrimeSum_def {n m k : ℕ} (c d : MixedCode n m k) :
    codePrimeSum c d ↔
      ((∃ i : Fin n, max (c.1 i) (d.1 i) = 1 ∧ ∀ i', i' ≠ i → max (c.1 i') (d.1 i') = 2) ∧
        (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
        (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
      ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
        (∃ j : Fin m, max (c.2.1 j) (d.2.1 j) = 1 ∧ ∀ j', j' ≠ j → max (c.2.1 j') (d.2.1 j') = 2) ∧
        (∀ t : Fin k, (c.2.2 t || d.2.2 t) = true)) ∨
      ((∀ i : Fin n, max (c.1 i) (d.1 i) = 2) ∧
        (∀ j : Fin m, max (c.2.1 j) (d.2.1 j) = 2) ∧
        (∃ t : Fin k, (c.2.2 t = false ∧ d.2.2 t = false) ∧
          ∀ t', t' ≠ t → (c.2.2 t' || d.2.2 t') = true)) :=
  Iff.rfl

/-- Exhaustive case split on `Fin 3`. -/
theorem fin3_cases_mixed (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-- Left absorption of `2 : Fin 3` under `max`. -/
theorem fin3_max_two_left_mixed (a : Fin 3) : max 2 a = 2 := by
  fin_cases a <;> decide

/-- Right absorption of `2 : Fin 3` under `max`. -/
theorem fin3_max_two_right_mixed (a : Fin 3) : max a 2 = 2 := by
  fin_cases a <;> decide

/-- Bound `a ≤ 1` for `a : Fin 3` with `a ≠ 2`. -/
theorem fin3_le_one_of_ne_two_mixed {a : Fin 3} (h : a ≠ 2) : a ≤ 1 := by
  rcases fin3_cases_mixed a with rfl | rfl | rfl
  · decide
  · decide
  · exact (h rfl).elim

/-- Equality criterion in `Fin 3` from `= 1` and `= 2` equivalences. -/
theorem fin3_eq_of_iff_mixed {a b : Fin 3} (h1 : a = 1 ↔ b = 1) (h2 : a = 2 ↔ b = 2) :
    a = b := by
  rcases fin3_cases_mixed a with rfl | rfl | rfl <;>
  rcases fin3_cases_mixed b with rfl | rfl | rfl <;>
  simp_all

private lemma sup_eq_top_of_local {A : Type*} [CommRing A] [IsLocalRing A] {I J : Ideal A} :
    I ⊔ J = ⊤ ↔ I = ⊤ ∨ J = ⊤ := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hle : I ⊔ J ≤ IsLocalRing.maximalIdeal A :=
      sup_le (IsLocalRing.le_maximalIdeal hnot.1) (IsLocalRing.le_maximalIdeal hnot.2)
    rw [h] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
  · rintro (rfl | rfl) <;> simp

private lemma sup_isPrime_of_pir {A : Type*} [CommRing A]
    [IsArtinianRing A] [IsLocalRing A] [IsPrincipalIdealRing A] {I J : Ideal A} :
    (I ⊔ J).IsPrime ↔
      (I = IsLocalRing.maximalIdeal A ∧ J ≠ ⊤) ∨
        (I ≠ ⊤ ∧ J = IsLocalRing.maximalIdeal A) := by
  rw [isPrime_iff_eq_maximalIdeal_of_isArtinianRing_local]
  have hm_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  constructor
  · intro h
    have hIt : I ≠ ⊤ := fun hI ↦ hm_top (by rw [← h, hI, top_sup_eq])
    have hJt : J ≠ ⊤ := fun hJ ↦ hm_top (by rw [← h, hJ, sup_top_eq])
    by_cases hIm : I = IsLocalRing.maximalIdeal A
    · exact Or.inl ⟨hIm, hJt⟩
    · by_cases hJm : J = IsLocalRing.maximalIdeal A
      · exact Or.inr ⟨hIt, hJm⟩
      · exfalso
        have hlt := sup_lt_maximalIdeal_of_lt_of_lt
          (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hIt) hIm)
          (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hJt) hJm)
        exact hlt.ne h
  · rintro (⟨rfl, hJ⟩ | ⟨hI, rfl⟩)
    · exact sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hJ)
    · exact sup_eq_right.mpr (IsLocalRing.le_maximalIdeal hI)

private lemma sup_isPrime_of_uniqueNT {A : Type*} [CommRing A] [IsLocalRing A]
    (hu : HasUniqueNonTrivialIdeal A) {I J : Ideal A} :
    (I ⊔ J).IsPrime ↔
      (I = IsLocalRing.maximalIdeal A ∧ J ≠ ⊤) ∨
        (I ≠ ⊤ ∧ J = IsLocalRing.maximalIdeal A) := by
  rw [hu.isPrime_iff_eq_maximalIdeal]
  have hm0 : IsLocalRing.maximalIdeal A ≠ ⊥ := hu.maximalIdeal_ne_bot
  have hm2 : IsLocalRing.maximalIdeal A ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  constructor
  · intro h
    have hIt : I ≠ ⊤ := fun hI ↦ hm2 (by rw [← h, hI, top_sup_eq])
    have hJt : J ≠ ⊤ := fun hJ ↦ hm2 (by rw [← h, hJ, sup_top_eq])
    rcases hu.ideal_trichotomy I with rfl | hIm | hItop
    · rw [bot_sup_eq] at h
      exact Or.inr ⟨hIt, h⟩
    · exact Or.inl ⟨hIm, hJt⟩
    · exact (hIt hItop).elim
  · rintro (⟨rfl, hJ⟩ | ⟨hI, rfl⟩)
    · exact sup_eq_left.mpr (IsLocalRing.le_maximalIdeal hJ)
    · exact sup_eq_right.mpr (IsLocalRing.le_maximalIdeal hI)

private lemma sup_isPrime_of_field {K : Type*} [Field K] {I J : Ideal K} :
    (I ⊔ J).IsPrime ↔ I = ⊥ ∧ J = ⊥ := by
  constructor
  · intro hp
    rcases Ideal.eq_bot_or_top (I ⊔ J) with hbot | htop
    · exact sup_eq_bot_iff.mp hbot
    · exact (hp.ne_top htop).elim
  · rintro ⟨rfl, rfl⟩
    rw [bot_sup_eq]
    exact ⟨bot_ne_top, fun {a b} hab ↦ by simpa using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩

private lemma sup_eq_top_of_field {K : Type*} [Field K] {I J : Ideal K} :
    I ⊔ J = ⊤ ↔ I = ⊤ ∨ J = ⊤ := by
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;>
  rcases Ideal.eq_bot_or_top J with rfl | rfl <;>
  simp [bot_ne_top]

/-- Three-valued local ideal code: `2` for `⊤`, `1` for `maximalIdeal`, `0` strictly below. -/
noncomputable def localIdealCode {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) : Fin 3 := by
  classical
  exact if I = ⊤ then 2 else if I = IsLocalRing.maximalIdeal A then 1 else 0

/-- Characterization of `localIdealCode I = 2`. -/
theorem localIdealCode_eq_two {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A} :
    localIdealCode I = 2 ↔ I = ⊤ := by
  classical
  unfold localIdealCode
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h1 h).elim⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h1 h).elim⟩

/-- Characterization of `localIdealCode I = 1`. -/
theorem localIdealCode_eq_one {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A} :
    localIdealCode I = 1 ↔ I = IsLocalRing.maximalIdeal A := by
  classical
  have hm_top : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  unfold localIdealCode
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (hm_top (h.symm.trans h1)).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ (h2 h).elim⟩

/-- Characterization of `localIdealCode I = 0`. -/
theorem localIdealCode_eq_zero {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A} :
    localIdealCode I = 0 ↔ I < IsLocalRing.maximalIdeal A := by
  have h0 : localIdealCode I = 0 ↔ localIdealCode I ≠ 1 ∧ localIdealCode I ≠ 2 := by
    rcases fin3_cases_mixed (localIdealCode I) with h | h | h <;> simp [h]
  rw [h0, ne_eq, localIdealCode_eq_one, ne_eq, localIdealCode_eq_two]
  exact ⟨fun ⟨hm, ht⟩ ↦ lt_of_le_of_ne (IsLocalRing.le_maximalIdeal ht) hm,
    fun hlt ↦ ⟨hlt.ne, fun ht ↦ (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (top_le_iff.mp (ht ▸ hlt.le))⟩⟩

private lemma max_localIdealCode_eq_two {A : Type*} [CommRing A] [IsLocalRing A]
    {I J : Ideal A} :
    max (localIdealCode I) (localIdealCode J) = 2 ↔ I ⊔ J = ⊤ := by
  rw [sup_eq_top_of_local, ← localIdealCode_eq_two, ← localIdealCode_eq_two]
  rcases fin3_cases_mixed (localIdealCode I) with hI | hI | hI <;>
  rcases fin3_cases_mixed (localIdealCode J) with hJ | hJ | hJ <;>
  simp [hI, hJ]

private lemma max_localIdealCode_eq_one_iff {A : Type*} [CommRing A] [IsLocalRing A]
    {I J : Ideal A} :
    max (localIdealCode I) (localIdealCode J) = 1 ↔
      (I = IsLocalRing.maximalIdeal A ∧ J ≠ ⊤) ∨
        (I ≠ ⊤ ∧ J = IsLocalRing.maximalIdeal A) := by
  rw [← localIdealCode_eq_one, ← localIdealCode_eq_one,
    ne_eq, ← localIdealCode_eq_two, ne_eq, ← localIdealCode_eq_two]
  rcases fin3_cases_mixed (localIdealCode I) with hI | hI | hI <;>
  rcases fin3_cases_mixed (localIdealCode J) with hJ | hJ | hJ <;>
  simp [hI, hJ]

/-- Boolean ideal code on a field: `true` for `⊤`, `false` for `⊥`. -/
noncomputable def fieldIdealCode {K : Type*} [Field K] (I : Ideal K) : Bool := by
  classical
  exact decide (I = ⊤)

/-- Characterization of `fieldIdealCode I = true`. -/
theorem fieldIdealCode_eq_true {K : Type*} [Field K] {I : Ideal K} :
    fieldIdealCode I = true ↔ I = ⊤ := by
  classical
  simp [fieldIdealCode]

/-- Characterization of `fieldIdealCode I = false`. -/
theorem fieldIdealCode_eq_false {K : Type*} [Field K] {I : Ideal K} :
    fieldIdealCode I = false ↔ I = ⊥ := by
  classical
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;> simp [fieldIdealCode, bot_ne_top]

/-- Combinatorial twin-class map sending each ideal of `MixedRing R₁ R₂ F` to its
three-block class code in `MixedCode n m k`. -/
@[expose] noncomputable def mixedClass {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (I : NonTrivialIdeal (MixedRing R₁ R₂ F)) : MixedCode n m k :=
  let f := mixedIdealEquiv R₁ R₂ F I.1
  (fun i ↦ localIdealCode (f.1 i),
   fun j ↦ localIdealCode (f.2.1 j),
   fun t ↦ fieldIdealCode (f.2.2 t))

/-- No vertex of `PIS(MixedRing R₁ R₂ F)` has class `topMixedCode`. -/
theorem mixedClass_ne_top {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (I : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    mixedClass I ≠ topMixedCode n m k := by
  intro htop
  apply I.2.2
  apply (mixedIdealEquiv R₁ R₂ F).injective
  rw [map_top (mixedIdealEquiv R₁ R₂ F)]
  have h1 : ∀ i, (mixedIdealEquiv R₁ R₂ F I.1).1 i = ⊤ := fun i ↦
    localIdealCode_eq_two.mp (congrFun (congrArg Prod.fst htop) i)
  have h2 : ∀ j, (mixedIdealEquiv R₁ R₂ F I.1).2.1 j = ⊤ := fun j ↦
    localIdealCode_eq_two.mp (congrFun (congrArg (Prod.fst ∘ Prod.snd) htop) j)
  have h3 : ∀ t, (mixedIdealEquiv R₁ R₂ F I.1).2.2 t = ⊤ := fun t ↦
    fieldIdealCode_eq_true.mp (congrFun (congrArg (Prod.snd ∘ Prod.snd) htop) t)
  exact Prod.ext (funext h1) (Prod.ext (funext h2) (funext h3))

/-- When `n = 0`, no vertex of `PIS(MixedRing R₁ R₂ F)` has class `botMixedCode`. -/
theorem mixedClass_ne_bot_of_n_eq_zero {m k : ℕ}
    {R₁ : Fin 0 → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (I : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    mixedClass I ≠ botMixedCode 0 m k := by
  intro hbot
  apply I.2.1
  apply (mixedIdealEquiv R₁ R₂ F).injective
  rw [map_bot]
  have h1 : ∀ i : Fin 0, (mixedIdealEquiv R₁ R₂ F I.1).1 i = ⊥ := fun i ↦ Fin.elim0 i
  have h2 : ∀ j, (mixedIdealEquiv R₁ R₂ F I.1).2.1 j = ⊥ := by
    intro j
    have hj0 : localIdealCode ((mixedIdealEquiv R₁ R₂ F I.1).2.1 j) = 0 :=
      congrFun (congrArg (Prod.fst ∘ Prod.snd) hbot) j
    have hlt := localIdealCode_eq_zero.mp hj0
    rcases (hu j).ideal_trichotomy ((mixedIdealEquiv R₁ R₂ F I.1).2.1 j) with hb | hm | ht
    · exact hb
    · exact (hlt.ne hm).elim
    · exact ((IsLocalRing.maximalIdeal.isMaximal (R₂ j)).ne_top
        (top_le_iff.mp (ht ▸ hlt.le))).elim
  have h3 : ∀ t, (mixedIdealEquiv R₁ R₂ F I.1).2.2 t = ⊥ := fun t ↦
    fieldIdealCode_eq_false.mp (congrFun (congrArg (Prod.snd ∘ Prod.snd) hbot) t)
  exact Prod.ext (funext h1) (Prod.ext (funext h2) (funext h3))

/-- Adjacency in `PIS(MixedRing R₁ R₂ F)` is characterized by `codePrimeSum` on `mixedClass`. -/
theorem adj_mixedRing_iff_codePrimeSum {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (X Y : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj X Y ↔
      X ≠ Y ∧ codePrimeSum (mixedClass X) (mixedClass Y) := by
  rw [primeIdealSumGraph_adj, mixedIdeal_isPrime_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [map_sup, Prod.fst_sup, Prod.snd_sup, Pi.sup_apply]
  let x := mixedIdealEquiv R₁ R₂ F X.1
  let y := mixedIdealEquiv R₁ R₂ F Y.1
  change (((∃ i, (x.1 i ⊔ y.1 i).IsPrime ∧ ∀ i', i' ≠ i → x.1 i' ⊔ y.1 i' = ⊤) ∧
      x.2.1 ⊔ y.2.1 = ⊤ ∧ x.2.2 ⊔ y.2.2 = ⊤) ∨
    (x.1 ⊔ y.1 = ⊤ ∧ (∃ j, (x.2.1 j ⊔ y.2.1 j).IsPrime ∧ ∀ j', j' ≠ j → x.2.1 j' ⊔ y.2.1 j' = ⊤) ∧
      x.2.2 ⊔ y.2.2 = ⊤) ∨
    (x.1 ⊔ y.1 = ⊤ ∧ x.2.1 ⊔ y.2.1 = ⊤ ∧
      (∃ t, (x.2.2 t ⊔ y.2.2 t).IsPrime ∧ ∀ t', t' ≠ t → x.2.2 t' ⊔ y.2.2 t' = ⊤))) ↔
    codePrimeSum (mixedClass X) (mixedClass Y)
  have htop1 : x.1 ⊔ y.1 = ⊤ ↔
      ∀ i, max (localIdealCode (x.1 i)) (localIdealCode (y.1 i)) = 2 := by
    rw [funext_iff]
    exact forall_congr' fun i ↦ (max_localIdealCode_eq_two).symm
  have htop2 : x.2.1 ⊔ y.2.1 = ⊤ ↔
      ∀ j, max (localIdealCode (x.2.1 j)) (localIdealCode (y.2.1 j)) = 2 := by
    rw [funext_iff]
    exact forall_congr' fun j ↦ (max_localIdealCode_eq_two).symm
  have hbool_or : ∀ t : Fin k,
      (fieldIdealCode (x.2.2 t) || fieldIdealCode (y.2.2 t)) = true ↔ x.2.2 t ⊔ y.2.2 t = ⊤ := by
    intro t
    rw [Bool.or_eq_true, fieldIdealCode_eq_true, fieldIdealCode_eq_true, sup_eq_top_of_field]
  have htop3 : x.2.2 ⊔ y.2.2 = ⊤ ↔
      ∀ t, (fieldIdealCode (x.2.2 t) || fieldIdealCode (y.2.2 t)) = true := by
    rw [funext_iff]
    exact forall_congr' fun t ↦ (hbool_or t).symm
  have hpr1 : ∀ i : Fin n, (x.1 i ⊔ y.1 i).IsPrime ↔
      max (localIdealCode (x.1 i)) (localIdealCode (y.1 i)) = 1 :=
    fun i ↦ (sup_isPrime_of_pir).trans (max_localIdealCode_eq_one_iff).symm
  have hpr2 : ∀ j : Fin m, (x.2.1 j ⊔ y.2.1 j).IsPrime ↔
      max (localIdealCode (x.2.1 j)) (localIdealCode (y.2.1 j)) = 1 :=
    fun j ↦ (sup_isPrime_of_uniqueNT (hu j)).trans (max_localIdealCode_eq_one_iff).symm
  have hpr3 : ∀ t : Fin k, (x.2.2 t ⊔ y.2.2 t).IsPrime ↔
      (fieldIdealCode (x.2.2 t) = false ∧ fieldIdealCode (y.2.2 t) = false) := by
    intro t
    rw [sup_isPrime_of_field, fieldIdealCode_eq_false, fieldIdealCode_eq_false]
  unfold codePrimeSum mixedClass
  dsimp only
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine and_congr ?_ (and_congr htop2 htop3)
    exact exists_congr fun i ↦ and_congr (hpr1 i)
      (forall_congr' fun i' ↦ imp_congr_right fun _ ↦ (max_localIdealCode_eq_two).symm)
  · refine and_congr htop1 (and_congr ?_ htop3)
    exact exists_congr fun j ↦ and_congr (hpr2 j)
      (forall_congr' fun j' ↦ imp_congr_right fun _ ↦ (max_localIdealCode_eq_two).symm)
  · refine and_congr htop1 (and_congr htop2 ?_)
    exact exists_congr fun t ↦ and_congr (hpr3 t)
      (forall_congr' fun t' ↦ imp_congr_right fun _ ↦ (hbool_or t').symm)

/-- Equal class codes determine equal `S₂` and `S₃` projections; any discrepancy between
distinct vertices in the same class occurs at an `S₁`-coordinate with class `0`. -/
theorem exists_pir_zero_of_mixedClass_eq_of_ne {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    {X Y : NonTrivialIdeal (MixedRing R₁ R₂ F)}
    (hcls : mixedClass X = mixedClass Y) (hne : X ≠ Y) :
    ∃ i : Fin n, (mixedClass X).1 i = 0 := by
  let x := mixedIdealEquiv R₁ R₂ F X.1
  let y := mixedIdealEquiv R₁ R₂ F Y.1
  have h1 : ∀ i, localIdealCode (x.1 i) = localIdealCode (y.1 i) :=
    fun i ↦ congrFun (congrArg Prod.fst hcls) i
  have h2 : ∀ j, localIdealCode (x.2.1 j) = localIdealCode (y.2.1 j) :=
    fun j ↦ congrFun (congrArg (Prod.fst ∘ Prod.snd) hcls) j
  have h3 : ∀ t, fieldIdealCode (x.2.2 t) = fieldIdealCode (y.2.2 t) :=
    fun t ↦ congrFun (congrArg (Prod.snd ∘ Prod.snd) hcls) t
  have hx2 : x.2.1 = y.2.1 := by
    funext j
    have hj := h2 j
    rcases (hu j).ideal_trichotomy (x.2.1 j) with hxb | hxm | hxt <;>
    rcases (hu j).ideal_trichotomy (y.2.1 j) with hyb | hym | hyt
    · exact hxb.trans hyb.symm
    · exfalso
      have hy1 : localIdealCode (y.2.1 j) = 1 := localIdealCode_eq_one.mpr hym
      have hx1 : x.2.1 j = IsLocalRing.maximalIdeal (R₂ j) :=
        localIdealCode_eq_one.mp (hj.trans hy1)
      exact (hu j).maximalIdeal_ne_bot (hx1.symm.trans hxb)
    · exfalso
      have hy2 : localIdealCode (y.2.1 j) = 2 := localIdealCode_eq_two.mpr hyt
      have hx2' : x.2.1 j = ⊤ := localIdealCode_eq_two.mp (hj.trans hy2)
      exact bot_ne_top (hxb.symm.trans hx2')
    · exfalso
      have hx1 : localIdealCode (x.2.1 j) = 1 := localIdealCode_eq_one.mpr hxm
      have hy1 : y.2.1 j = IsLocalRing.maximalIdeal (R₂ j) :=
        localIdealCode_eq_one.mp (hj.symm.trans hx1)
      exact (hu j).maximalIdeal_ne_bot (hy1.symm.trans hyb)
    · exact hxm.trans hym.symm
    · exfalso
      have hy2 : localIdealCode (y.2.1 j) = 2 := localIdealCode_eq_two.mpr hyt
      have hx2' : x.2.1 j = ⊤ := localIdealCode_eq_two.mp (hj.trans hy2)
      exact (IsLocalRing.maximalIdeal.isMaximal (R₂ j)).ne_top (hxm.symm.trans hx2')
    · exfalso
      have hx2' : localIdealCode (x.2.1 j) = 2 := localIdealCode_eq_two.mpr hxt
      have hy2 : y.2.1 j = ⊤ := localIdealCode_eq_two.mp (hj.symm.trans hx2')
      exact bot_ne_top (hyb.symm.trans hy2)
    · exfalso
      have hx2' : localIdealCode (x.2.1 j) = 2 := localIdealCode_eq_two.mpr hxt
      have hy2 : y.2.1 j = ⊤ := localIdealCode_eq_two.mp (hj.symm.trans hx2')
      exact (IsLocalRing.maximalIdeal.isMaximal (R₂ j)).ne_top (hym.symm.trans hy2)
    · exact hxt.trans hyt.symm
  have hx3 : x.2.2 = y.2.2 := by
    funext t
    have ht := h3 t
    rcases Ideal.eq_bot_or_top (x.2.2 t) with hxb | hxt <;>
    rcases Ideal.eq_bot_or_top (y.2.2 t) with hyb | hyt
    · exact hxb.trans hyb.symm
    · exfalso
      have hxF := fieldIdealCode_eq_false.mpr hxb
      have hyT := fieldIdealCode_eq_true.mpr hyt
      exact Bool.false_ne_true (hxF.symm.trans (ht.trans hyT))
    · exfalso
      have hxT := fieldIdealCode_eq_true.mpr hxt
      have hyF := fieldIdealCode_eq_false.mpr hyb
      exact Bool.false_ne_true (hyF.symm.trans (ht.symm.trans hxT))
    · exact hxt.trans hyt.symm
  have hex_ne : ∃ i : Fin n, x.1 i ≠ y.1 i := by
    by_contra hall
    push Not at hall
    apply hne
    apply Subtype.ext
    apply (mixedIdealEquiv R₁ R₂ F).injective
    exact Prod.ext (funext hall) (Prod.ext hx2 hx3)
  obtain ⟨i, hi_ne⟩ := hex_ne
  refine ⟨i, ?_⟩
  change localIdealCode (x.1 i) = 0
  rcases fin3_cases_mixed (localIdealCode (x.1 i)) with h0 | h1i | h2i
  · exact h0
  · exfalso
    have hx_m := localIdealCode_eq_one.mp h1i
    have hy_m := localIdealCode_eq_one.mp ((h1 i).symm.trans h1i)
    exact hi_ne (hx_m.trans hy_m.symm)
  · exfalso
    have hx_t := localIdealCode_eq_two.mp h2i
    have hy_t := localIdealCode_eq_two.mp ((h1 i).symm.trans h2i)
    exact hi_ne (hx_t.trans hy_t.symm)

/-- If `c.1 i = 0` and `d.1 i = 0` for some `i : Fin n`, then `¬ codePrimeSum c d`. -/
theorem not_codePrimeSum_of_zero {n m k : ℕ} {c d : MixedCode n m k} {i : Fin n}
    (hc : c.1 i = 0) (hd : d.1 i = 0) :
    ¬ codePrimeSum c d := by
  rintro (⟨⟨i₀, hi₀, hrest⟩, _, _⟩ | ⟨htop, _, _⟩ | ⟨htop, _, _⟩)
  · by_cases h : i = i₀
    · subst h; simp [hc, hd] at hi₀
    · have := hrest i h; simp [hc, hd] at this
  · have := htop i; simp [hc, hd] at this
  · have := htop i; simp [hc, hd] at this

/-- Vertices in the same `mixedClass` have identical open neighborhoods in
`PIS(MixedRing R₁ R₂ F)`. -/
theorem twin_of_mixedClass_eq {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    {X Y : NonTrivialIdeal (MixedRing R₁ R₂ F)}
    (hcls : mixedClass X = mixedClass Y) (Z : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj X Z ↔
      (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj Y Z := by
  have hstep : ∀ A B : NonTrivialIdeal (MixedRing R₁ R₂ F), mixedClass A = mixedClass B →
      (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj A Z →
      (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj B Z := by
    intro A B hab hadj
    rw [adj_mixedRing_iff_codePrimeSum hu] at hadj ⊢
    refine ⟨?_, hab ▸ hadj.2⟩
    intro hBZ
    subst hBZ
    obtain ⟨i, hi0⟩ := exists_pir_zero_of_mixedClass_eq_of_ne hu hab hadj.1
    exact not_codePrimeSum_of_zero hi0 (hab ▸ hi0) hadj.2
  exact ⟨hstep X Y hcls, hstep Y X hcls.symm⟩

/-! ### Constructive decoding of `MixedCode` and diameter bound -/

/-- Construct a non-trivial ideal of `MixedRing R₁ R₂ F` from a triple of factor-ideal tuples. -/
def mkMixedNT {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)]
    {F : Fin k → Type*} [∀ t, CommRing (F t)]
    (f : (∀ i, Ideal (R₁ i)) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)))
    (hbot : f ≠ ⊥) (htop : f ≠ ⊤) :
    NonTrivialIdeal (MixedRing R₁ R₂ F) :=
  ⟨(mixedIdealEquiv R₁ R₂ F).symm f,
    fun h ↦ hbot ((mixedIdealEquiv R₁ R₂ F).symm.injective (by simpa using h)),
    fun h ↦ htop ((mixedIdealEquiv R₁ R₂ F).symm.injective (by simpa using h))⟩

/-- Evaluation of `mixedIdealEquiv` on `mkMixedNT`. -/
@[simp] theorem mixedIdealEquiv_mkMixedNT {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)]
    {F : Fin k → Type*} [∀ t, CommRing (F t)]
    (f : (∀ i, Ideal (R₁ i)) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)))
    (hbot : f ≠ ⊥) (htop : f ≠ ⊤) :
    mixedIdealEquiv R₁ R₂ F (mkMixedNT f hbot htop).1 = f :=
  (mixedIdealEquiv R₁ R₂ F).apply_symm_apply f

/-- Decode a `MixedCode` into a triple of factor ideals using `⊥, maximalIdeal, ⊤` on local
factors and `⊥, ⊤` on field factors. -/
@[expose] noncomputable def decodeMixedCode {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (c : MixedCode n m k) :
    (∀ i, Ideal (R₁ i)) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)) :=
  (fun i ↦ if c.1 i = 0 then ⊥ else if c.1 i = 1 then IsLocalRing.maximalIdeal (R₁ i) else ⊤,
   fun j ↦ if c.2.1 j = 0 then ⊥ else if c.2.1 j = 1 then IsLocalRing.maximalIdeal (R₂ j) else ⊤,
   fun t ↦ if c.2.2 t then ⊤ else ⊥)

/-- `decodeMixedCode` is non-bottom whenever `c ≠ botMixedCode`. -/
theorem decodeMixedCode_ne_bot {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    (hm₁_bot : ∀ i, IsLocalRing.maximalIdeal (R₁ i) ≠ ⊥)
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hm₂_bot : ∀ j, IsLocalRing.maximalIdeal (R₂ j) ≠ ⊥)
    {F : Fin k → Type*} [∀ t, Field (F t)]
    {c : MixedCode n m k} (hc : c ≠ botMixedCode n m k) :
    decodeMixedCode R₁ R₂ F c ≠ ⊥ := by
  intro hbot
  apply hc
  have h1 : c.1 = fun _ ↦ 0 := by
    funext i
    have hi : (decodeMixedCode R₁ R₂ F c).1 i = ⊥ :=
      congrFun (congrArg Prod.fst hbot) i
    dsimp only [decodeMixedCode] at hi
    split_ifs at hi with h0 h1'
    · exact h0
    · exact (hm₁_bot i hi).elim
    · have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
      exact (hm_top (top_le_iff.mp (hi.symm ▸ bot_le))).elim
  have h2 : c.2.1 = fun _ ↦ 0 := by
    funext j
    have hj : (decodeMixedCode R₁ R₂ F c).2.1 j = ⊥ :=
      congrFun (congrArg (Prod.fst ∘ Prod.snd) hbot) j
    dsimp only [decodeMixedCode] at hj
    split_ifs at hj with h0 h1'
    · exact h0
    · exact (hm₂_bot j hj).elim
    · have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₂ j)).ne_top
      exact (hm_top (top_le_iff.mp (hj.symm ▸ bot_le))).elim
  have h3 : c.2.2 = fun _ ↦ false := by
    funext t
    have ht : (decodeMixedCode R₁ R₂ F c).2.2 t = ⊥ :=
      congrFun (congrArg (Prod.snd ∘ Prod.snd) hbot) t
    dsimp only [decodeMixedCode] at ht
    cases hct : c.2.2 t
    · rfl
    · simp [hct, top_ne_bot] at ht
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- `decodeMixedCode` is proper whenever `c ≠ topMixedCode`. -/
theorem decodeMixedCode_ne_top {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    {F : Fin k → Type*} [∀ t, Field (F t)]
    {c : MixedCode n m k} (hc : c ≠ topMixedCode n m k) :
    decodeMixedCode R₁ R₂ F c ≠ ⊤ := by
  intro htop
  apply hc
  have h1 : c.1 = fun _ ↦ 2 := by
    funext i
    have hi : (decodeMixedCode R₁ R₂ F c).1 i = ⊤ :=
      congrFun (congrArg Prod.fst htop) i
    dsimp only [decodeMixedCode] at hi
    have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₁ i)).ne_top
    split_ifs at hi with h0 h1'
    · exact (hm_top (top_le_iff.mp (hi ▸ bot_le))).elim
    · exact (hm_top hi).elim
    · rcases fin3_cases_mixed (c.1 i) with ha | ha | ha <;> simp_all
  have h2 : c.2.1 = fun _ ↦ 2 := by
    funext j
    have hj : (decodeMixedCode R₁ R₂ F c).2.1 j = ⊤ :=
      congrFun (congrArg (Prod.fst ∘ Prod.snd) htop) j
    dsimp only [decodeMixedCode] at hj
    have hm_top := (IsLocalRing.maximalIdeal.isMaximal (R₂ j)).ne_top
    split_ifs at hj with h0 h1'
    · exact (hm_top (top_le_iff.mp (hj ▸ bot_le))).elim
    · exact (hm_top hj).elim
    · rcases fin3_cases_mixed (c.2.1 j) with ha | ha | ha <;> simp_all
  have h3 : c.2.2 = fun _ ↦ true := by
    funext t
    have ht : (decodeMixedCode R₁ R₂ F c).2.2 t = ⊤ :=
      congrFun (congrArg (Prod.snd ∘ Prod.snd) htop) t
    dsimp only [decodeMixedCode] at ht
    cases hct : c.2.2 t
    · simp [hct, bot_ne_top] at ht
    · rfl
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- `mixedClass` is a left inverse to `decodeMixedCode`. -/
theorem mixedClass_decodeMixedCode {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    (hm₁_bot : ∀ i, IsLocalRing.maximalIdeal (R₁ i) ≠ ⊥)
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hm₂_bot : ∀ j, IsLocalRing.maximalIdeal (R₂ j) ≠ ⊥)
    {F : Fin k → Type*} [∀ t, Field (F t)]
    {c : MixedCode n m k} (hbot : c ≠ botMixedCode n m k) (htop : c ≠ topMixedCode n m k) :
    mixedClass (mkMixedNT (decodeMixedCode R₁ R₂ F c)
      (decodeMixedCode_ne_bot hm₁_bot hm₂_bot hbot)
      (decodeMixedCode_ne_top htop)) = c := by
  unfold mixedClass
  rw [mixedIdealEquiv_mkMixedNT]
  have h1 : (fun i ↦ localIdealCode ((decodeMixedCode R₁ R₂ F c).1 i)) = c.1 := by
    funext i
    dsimp only [decodeMixedCode]
    rcases fin3_cases_mixed (c.1 i) with h | h | h
    · simp only [h, ↓reduceIte]
      exact localIdealCode_eq_zero.mpr (lt_of_le_of_ne bot_le (hm₁_bot i).symm)
    · simp only [h, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
      exact localIdealCode_eq_one.mpr rfl
    · simp only [h, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
      exact localIdealCode_eq_two.mpr rfl
  have h2 : (fun j ↦ localIdealCode ((decodeMixedCode R₁ R₂ F c).2.1 j)) = c.2.1 := by
    funext j
    dsimp only [decodeMixedCode]
    rcases fin3_cases_mixed (c.2.1 j) with h | h | h
    · simp only [h, ↓reduceIte]
      exact localIdealCode_eq_zero.mpr (lt_of_le_of_ne bot_le (hm₂_bot j).symm)
    · simp only [h, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
      exact localIdealCode_eq_one.mpr rfl
    · simp only [h, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
      exact localIdealCode_eq_two.mpr rfl
  have h3 : (fun t ↦ fieldIdealCode ((decodeMixedCode R₁ R₂ F c).2.2 t)) = c.2.2 := by
    funext t
    dsimp only [decodeMixedCode]
    cases h : c.2.2 t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fieldIdealCode_eq_false.mpr rfl
    · simp only [↓reduceIte]
      exact fieldIdealCode_eq_true.mpr rfl
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Sum-index type for the `n + m + k` coordinates of `MixedCode n m k`. -/
abbrev MixedIdx (n m k : ℕ) : Type := Fin n ⊕ Fin m ⊕ Fin k

/-- Predicate that coordinate `r : MixedIdx n m k` of `c : MixedCode n m k` is top (`2` or
`true`). -/
@[expose] def isTopAt {n m k : ℕ} (c : MixedCode n m k) : MixedIdx n m k → Prop
  | .inl i => c.1 i = 2
  | .inr (.inl j) => c.2.1 j = 2
  | .inr (.inr t) => c.2.2 t = true

private def primeMaskCode {n m k : ℕ} (P : MixedIdx n m k → Bool) : MixedCode n m k :=
  (fun i ↦ if P (.inl i) then 1 else 2,
   fun j ↦ if P (.inr (.inl j)) then 1 else 2,
   fun t ↦ !(P (.inr (.inr t))))

private lemma primeMaskCode_ne_bot {n m k : ℕ} {P : MixedIdx n m k → Bool}
    (hex : ∃ r : MixedIdx n m k, P r = false) :
    primeMaskCode P ≠ botMixedCode n m k := by
  intro h
  rcases hex with ⟨r, hPr⟩
  match r with
  | .inl i =>
    have hi := congrFun (congrArg Prod.fst h) i
    simp [primeMaskCode, botMixedCode, hPr] at hi
  | .inr (.inl j) =>
    have hj := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j
    simp [primeMaskCode, botMixedCode, hPr] at hj
  | .inr (.inr t) =>
    have ht := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) t
    simp [primeMaskCode, botMixedCode, hPr] at ht

private lemma primeMaskCode_ne_top {n m k : ℕ} {P : MixedIdx n m k → Bool}
    {r : MixedIdx n m k} (hPr : P r = true) :
    primeMaskCode P ≠ topMixedCode n m k := by
  intro h
  match r with
  | .inl i =>
    have hi := congrFun (congrArg Prod.fst h) i
    simp [primeMaskCode, topMixedCode, hPr] at hi
  | .inr (.inl j) =>
    have hj := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j
    simp [primeMaskCode, topMixedCode, hPr] at hj
  | .inr (.inr t) =>
    have ht := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) t
    simp [primeMaskCode, topMixedCode, hPr] at ht

private lemma codePrimeSum_primeMaskCode {n m k : ℕ} {c : MixedCode n m k}
    {P : MixedIdx n m k → Bool} {r : MixedIdx n m k}
    (hPr : P r = true) (hcr : ¬ isTopAt c r)
    (hrest : ∀ s : MixedIdx n m k, s ≠ r → P s = false ∨ isTopAt c s) :
    codePrimeSum c (primeMaskCode P) := by
  have htop_i : ∀ i : Fin n, (.inl i : MixedIdx n m k) ≠ r →
      max (c.1 i) ((primeMaskCode P).1 i) = 2 := by
    intro i hi
    rcases hrest (.inl i) hi with hP | hT
    · simp [primeMaskCode, hP, fin3_max_two_right_mixed]
    · change c.1 i = 2 at hT
      simp [hT, fin3_max_two_left_mixed]
  have htop_j : ∀ j : Fin m, (.inr (.inl j) : MixedIdx n m k) ≠ r →
      max (c.2.1 j) ((primeMaskCode P).2.1 j) = 2 := by
    intro j hj
    rcases hrest (.inr (.inl j)) hj with hP | hT
    · simp [primeMaskCode, hP, fin3_max_two_right_mixed]
    · change c.2.1 j = 2 at hT
      simp [hT, fin3_max_two_left_mixed]
  have htop_t : ∀ t : Fin k, (.inr (.inr t) : MixedIdx n m k) ≠ r →
      (c.2.2 t || (primeMaskCode P).2.2 t) = true := by
    intro t ht
    rcases hrest (.inr (.inr t)) ht with hP | hT
    · simp [primeMaskCode, hP]
    · change c.2.2 t = true at hT
      simp [hT]
  match r with
  | .inl i =>
    left
    refine ⟨⟨i, ?_, fun i' hi' ↦ htop_i i' (fun h ↦ hi' (Sum.inl.inj h))⟩,
      fun j ↦ htop_j j (by simp), fun t ↦ htop_t t (by simp)⟩
    simp [primeMaskCode, hPr, max_eq_right (fin3_le_one_of_ne_two_mixed hcr)]
  | .inr (.inl j) =>
    right; left
    refine ⟨fun i ↦ htop_i i (by simp),
      ⟨j, ?_, fun j' hj' ↦ htop_j j' (fun h ↦ hj' (Sum.inl.inj (Sum.inr.inj h)))⟩,
      fun t ↦ htop_t t (by simp)⟩
    simp [primeMaskCode, hPr, max_eq_right (fin3_le_one_of_ne_two_mixed hcr)]
  | .inr (.inr t) =>
    right; right
    refine ⟨fun i ↦ htop_i i (by simp), fun j ↦ htop_j j (by simp),
      ⟨t, ?_, fun t' ht' ↦ htop_t t' (fun h ↦ ht' (Sum.inr.inj (Sum.inr.inj h)))⟩⟩
    have hcf : c.2.2 t = false := by
      change ¬ c.2.2 t = true at hcr
      cases h : c.2.2 t <;> simp_all
    refine ⟨hcf, ?_⟩
    simp [primeMaskCode, hPr]

/-- Diameter bound `edist u v ≤ 2` in `PIS(MixedRing R₁ R₂ F)` whenever `3 ≤ n + m + k`. -/
theorem edist_le_two_mixedRing {n m k : ℕ} (hsum : 3 ≤ n + m + k)
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (u v : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    (primeIdealSumGraph (MixedRing R₁ R₂ F)).edist u v ≤ 2 := by
  by_cases huv : u = v
  · rw [huv, SimpleGraph.edist_self]; exact bot_le
  by_cases hadj : (primeIdealSumGraph (MixedRing R₁ R₂ F)).Adj u v
  · exact ((edist_eq_one_iff_adj _).mpr hadj).le.trans (by norm_num)
  have hm₁_bot : ∀ i, IsLocalRing.maximalIdeal (R₁ i) ≠ ⊥ := fun i hbot ↦ by
    have hsq := (maximalIdeal_sq_ne_bot_and_lt (hR₁ i)).2
    exact not_lt_of_ge bot_le (hbot ▸ hsq)
  have hm₂_bot : ∀ j, IsLocalRing.maximalIdeal (R₂ j) ≠ ⊥ := fun j ↦ (hu j).maximalIdeal_ne_bot
  have hcard_idx : Fintype.card (MixedIdx n m k) = n + m + k := by
    simp [MixedIdx, Nat.add_assoc]
  have hex_not_top : ∀ c : MixedCode n m k, c ≠ topMixedCode n m k →
      ∃ r : MixedIdx n m k, ¬ isTopAt c r := by
    intro c hc
    by_contra hall
    push Not at hall
    apply hc
    refine Prod.ext (funext fun i ↦ hall (.inl i))
      (Prod.ext (funext fun j ↦ hall (.inr (.inl j))) (funext fun t ↦ hall (.inr (.inr t))))
  by_cases hshare : ∃ r : MixedIdx n m k, ¬ isTopAt (mixedClass u) r ∧ ¬ isTopAt (mixedClass v) r
  · obtain ⟨r, hur, hvr⟩ := hshare
    let P : MixedIdx n m k → Bool := fun s ↦ decide (s = r)
    have hex_other : ∃ s : MixedIdx n m k, s ≠ r := by
      by_contra hall
      push Not at hall
      have hle1 : Fintype.card (MixedIdx n m k) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨s₀, hs₀⟩ := hex_other
    have hw_bot : primeMaskCode P ≠ botMixedCode n m k :=
      primeMaskCode_ne_bot ⟨s₀, by simp [P, hs₀]⟩
    have hw_top : primeMaskCode P ≠ topMixedCode n m k :=
      primeMaskCode_ne_top (r := r) (by simp [P])
    let w := mkMixedNT (decodeMixedCode R₁ R₂ F (primeMaskCode P))
      (decodeMixedCode_ne_bot hm₁_bot hm₂_bot hw_bot)
      (decodeMixedCode_ne_top hw_top)
    have hw_cls : mixedClass w = primeMaskCode P :=
      mixedClass_decodeMixedCode hm₁_bot hm₂_bot hw_bot hw_top
    have hprim_u : codePrimeSum (mixedClass u) (mixedClass w) := by
      rw [hw_cls]
      exact codePrimeSum_primeMaskCode (by simp [P]) hur fun s hs ↦ Or.inl (by simp [P, hs])
    have hprim_v : codePrimeSum (mixedClass v) (mixedClass w) := by
      rw [hw_cls]
      exact codePrimeSum_primeMaskCode (by simp [P]) hvr fun s hs ↦ Or.inl (by simp [P, hs])
    have huw : u ≠ w := by
      intro heq
      rw [← heq] at hprim_v
      have hsym := (adj_mixedRing_iff_codePrimeSum hu v u).mpr ⟨Ne.symm huv, hprim_v⟩
      exact hadj hsym.symm
    have hvw : v ≠ w := by
      intro heq
      rw [← heq] at hprim_u
      exact hadj ((adj_mixedRing_iff_codePrimeSum hu u v).mpr ⟨huv, hprim_u⟩)
    exact edist_le_two_of_exists_adj _
      ((adj_mixedRing_iff_codePrimeSum hu u w).mpr ⟨huw, hprim_u⟩)
      ((adj_mixedRing_iff_codePrimeSum hu v w).mpr ⟨hvw, hprim_v⟩).symm
  · push Not at hshare
    obtain ⟨r₁, hur₁⟩ := hex_not_top (mixedClass u) (mixedClass_ne_top u)
    obtain ⟨r₂, hvr₂⟩ := hex_not_top (mixedClass v) (mixedClass_ne_top v)
    have hvr₁ : isTopAt (mixedClass v) r₁ := hshare r₁ hur₁
    have hur₂ : isTopAt (mixedClass u) r₂ := by
      by_contra h
      exact hvr₂ (hshare r₂ h)
    let P : MixedIdx n m k → Bool := fun s ↦ decide (s = r₁ ∨ s = r₂)
    have hex_s₃ : ∃ s₃ : MixedIdx n m k, s₃ ≠ r₁ ∧ s₃ ≠ r₂ := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (MixedIdx n m k)) ⊆ {r₁, r₂} := by
        intro s _
        by_cases hs : s = r₁
        · simp [hs]
        · simp [hall s hs]
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ, hcard_idx] at hle
      omega
    obtain ⟨s₃, hs₃₁, hs₃₂⟩ := hex_s₃
    have hw_bot : primeMaskCode P ≠ botMixedCode n m k :=
      primeMaskCode_ne_bot ⟨s₃, by simp [P, hs₃₁, hs₃₂]⟩
    have hw_top : primeMaskCode P ≠ topMixedCode n m k :=
      primeMaskCode_ne_top (r := r₁) (by simp [P])
    let w := mkMixedNT (decodeMixedCode R₁ R₂ F (primeMaskCode P))
      (decodeMixedCode_ne_bot hm₁_bot hm₂_bot hw_bot)
      (decodeMixedCode_ne_top hw_top)
    have hw_cls : mixedClass w = primeMaskCode P :=
      mixedClass_decodeMixedCode hm₁_bot hm₂_bot hw_bot hw_top
    have hPr₂ : P r₂ = true := by simp [P]
    have hPr₁ : P r₁ = true := by simp [P]
    have hw_not_top_r₂ : ¬ isTopAt (mixedClass w) r₂ := by
      rw [hw_cls]
      cases r₂ with
      | inl i => simp [isTopAt, primeMaskCode, hPr₂]
      | inr s => cases s <;> simp [isTopAt, primeMaskCode, hPr₂]
    have hw_not_top_r₁ : ¬ isTopAt (mixedClass w) r₁ := by
      rw [hw_cls]
      cases r₁ with
      | inl i => simp [isTopAt, primeMaskCode, hPr₁]
      | inr s => cases s <;> simp [isTopAt, primeMaskCode, hPr₁]
    have huw : u ≠ w := fun h ↦ hw_not_top_r₂ (h ▸ hur₂)
    have hvw : v ≠ w := fun h ↦ hw_not_top_r₁ (h ▸ hvr₁)
    have hprim_u : codePrimeSum (mixedClass u) (mixedClass w) := by
      rw [hw_cls]
      refine codePrimeSum_primeMaskCode (r := r₁) hPr₁ hur₁ fun s hs ↦ ?_
      by_cases hs₂ : s = r₂
      · subst hs₂; exact Or.inr hur₂
      · exact Or.inl (by simp [P, hs, hs₂])
    have hprim_v : codePrimeSum (mixedClass v) (mixedClass w) := by
      rw [hw_cls]
      refine codePrimeSum_primeMaskCode (r := r₂) hPr₂ hvr₂ fun s hs ↦ ?_
      by_cases hs₁ : s = r₁
      · subst hs₁; exact Or.inr hvr₁
      · exact Or.inl (by simp [P, hs₁, hs])
    exact edist_le_two_of_exists_adj _
      ((adj_mixedRing_iff_codePrimeSum hu u w).mpr ⟨huw, hprim_u⟩)
      ((adj_mixedRing_iff_codePrimeSum hu v w).mpr ⟨hvw, hprim_v⟩).symm

end CombinatorialModel

/-! ### Realized twin classes and special singleton codes -/

section ValidCodes

/-- Cardinality of `MixedCode n m k`. -/
theorem card_mixedCode (n m k : ℕ) :
    Fintype.card (MixedCode n m k) = 3 ^ (n + m) * 2 ^ k := by
  simp [MixedCode, pow_add, mul_assoc]

/-- The finite set of realized twin classes in `MixedCode n m k`:
`univ.erase topMixedCode` when `1 ≤ n`, and `univ \ {botMixedCode, topMixedCode}` when `n = 0`. -/
@[expose] def validMixedCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  if n = 0 then Finset.univ \ {botMixedCode n m k, topMixedCode n m k}
  else Finset.univ.erase (topMixedCode n m k)

/-- `botMixedCode` and `topMixedCode` are distinct whenever `1 ≤ n + m + k`. -/
theorem bot_ne_top_mixedCode (n m k : ℕ) (h : 1 ≤ n + m + k) :
    botMixedCode n m k ≠ topMixedCode n m k := by
  intro heq
  by_cases hn : 1 ≤ n
  · have := congrFun (congrArg Prod.fst heq) ⟨0, hn⟩
    simp [botMixedCode, topMixedCode] at this
  · by_cases hm : 1 ≤ m
    · have := congrFun (congrArg (Prod.fst ∘ Prod.snd) heq) ⟨0, hm⟩
      simp [botMixedCode, topMixedCode] at this
    · have hk : 1 ≤ k := by omega
      have := congrFun (congrArg (Prod.snd ∘ Prod.snd) heq) ⟨0, hk⟩
      simp [botMixedCode, topMixedCode] at this

/-- Cardinality of `validMixedCodes n m k` for `1 ≤ n`. -/
theorem card_validMixedCodes_pos {n m k : ℕ} (hn : 1 ≤ n) :
    (validMixedCodes n m k).card = 3 ^ (n + m) * 2 ^ k - 1 := by
  have hn0 : n ≠ 0 := by omega
  have hdef : validMixedCodes n m k = Finset.univ.erase (topMixedCode n m k) := by
    simp [validMixedCodes, hn0]
  rw [hdef, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_mixedCode]

/-- Cardinality of `validMixedCodes 0 m k` for `1 ≤ m + k`. -/
theorem card_validMixedCodes_zero {m k : ℕ} (hmk : 1 ≤ m + k) :
    (validMixedCodes 0 m k).card = 3 ^ m * 2 ^ k - 2 := by
  have hne := bot_ne_top_mixedCode 0 m k (by omega)
  have hdef : validMixedCodes 0 m k = Finset.univ \ {botMixedCode 0 m k, topMixedCode 0 m k} := rfl
  rw [hdef, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Finset.card_pair hne, card_mixedCode, zero_add]

/-- Every vertex of `PIS(MixedRing R₁ R₂ F)` has `mixedClass` in `validMixedCodes n m k`. -/
theorem mixedClass_mem_validMixedCodes {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsLocalRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)]
    (I : NonTrivialIdeal (MixedRing R₁ R₂ F)) :
    mixedClass I ∈ validMixedCodes n m k := by
  unfold validMixedCodes
  by_cases hn : n = 0
  · subst hn
    simp [mixedClass_ne_bot_of_n_eq_zero hu I, mixedClass_ne_top I]
  · simp [hn, mixedClass_ne_top I]

/-- Canonical representative vertex in `PIS(MixedRing R₁ R₂ F)` for any realized code
`c ∈ validMixedCodes n m k`. -/
@[expose] noncomputable def repOfValidCode {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    (c : MixedCode n m k) (hc : c ∈ validMixedCodes n m k) :
    NonTrivialIdeal (MixedRing R₁ R₂ F) := by
  classical
  have hm₁_bot : ∀ i, IsLocalRing.maximalIdeal (R₁ i) ≠ ⊥ := fun i hbot ↦
    not_lt_of_ge bot_le (hbot ▸ (maximalIdeal_sq_ne_bot_and_lt (hR₁ i)).2)
  have hm₂_bot : ∀ j, IsLocalRing.maximalIdeal (R₂ j) ≠ ⊥ := fun j ↦ (hu j).maximalIdeal_ne_bot
  have htop : c ≠ topMixedCode n m k := by
    unfold validMixedCodes at hc
    by_cases hn : n = 0 <;> simp_all
  by_cases hbot : c = botMixedCode n m k
  · have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      simp [validMixedCodes, hbot] at hc
    let i0 : Fin n := ⟨0, by omega⟩
    let fK : (∀ i, Ideal (R₁ i)) × (∀ j, Ideal (R₂ j)) × (∀ t, Ideal (F t)) :=
      (fun i ↦ IsLocalRing.maximalIdeal (R₁ i) ^ 2, fun _ ↦ ⊥, fun _ ↦ ⊥)
    have hfK_bot : fK ≠ ⊥ := fun h ↦
      (maximalIdeal_sq_ne_bot_and_lt (hR₁ i0)).1 (congrFun (congrArg Prod.fst h) i0)
    have hfK_top : fK ≠ ⊤ := fun h ↦ by
      have hsq := (maximalIdeal_sq_ne_bot_and_lt (hR₁ i0)).2
      have hti : IsLocalRing.maximalIdeal (R₁ i0) ^ 2 = ⊤ :=
        congrFun (congrArg Prod.fst h) i0
      exact (IsLocalRing.maximalIdeal.isMaximal (R₁ i0)).ne_top
        (top_le_iff.mp (hti ▸ hsq.le))
    exact mkMixedNT fK hfK_bot hfK_top
  · exact mkMixedNT (decodeMixedCode R₁ R₂ F c)
      (decodeMixedCode_ne_bot hm₁_bot hm₂_bot hbot)
      (decodeMixedCode_ne_top htop)

/-- `mixedClass` is a left inverse to `repOfValidCode`. -/
theorem mixedClass_repOfValidCode {n m k : ℕ}
    (R₁ : Fin n → Type*) [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    (R₂ : Fin m → Type*) [∀ j, CommRing (R₂ j)] [∀ j, IsLocalRing (R₂ j)]
    (F : Fin k → Type*) [∀ t, Field (F t)]
    (hR₁ : ∀ i, 2 ≤ Nat.card (NonTrivialIdeal (R₁ i)))
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    (c : MixedCode n m k) (hc : c ∈ validMixedCodes n m k) :
    mixedClass (repOfValidCode R₁ R₂ F hR₁ hu c hc) = c := by
  classical
  have hm₁_bot : ∀ i, IsLocalRing.maximalIdeal (R₁ i) ≠ ⊥ := fun i hbot ↦
    not_lt_of_ge bot_le (hbot ▸ (maximalIdeal_sq_ne_bot_and_lt (hR₁ i)).2)
  have hm₂_bot : ∀ j, IsLocalRing.maximalIdeal (R₂ j) ≠ ⊥ := fun j ↦ (hu j).maximalIdeal_ne_bot
  have htop : c ≠ topMixedCode n m k := by
    unfold validMixedCodes at hc
    by_cases hn : n = 0 <;> simp_all
  unfold repOfValidCode
  by_cases hbot : c = botMixedCode n m k
  · simp only [hbot, ↓reduceDIte]
    unfold mixedClass
    rw [mixedIdealEquiv_mkMixedNT]
    have h1 : (fun i ↦ localIdealCode (IsLocalRing.maximalIdeal (R₁ i) ^ 2)) = fun _ ↦ 0 := by
      funext i
      exact localIdealCode_eq_zero.mpr (maximalIdeal_sq_ne_bot_and_lt (hR₁ i)).2
    have h2 : (fun j ↦ localIdealCode (⊥ : Ideal (R₂ j))) = fun _ ↦ 0 := by
      funext j
      exact localIdealCode_eq_zero.mpr (lt_of_le_of_ne bot_le (hm₂_bot j).symm)
    have h3 : (fun t ↦ fieldIdealCode (⊥ : Ideal (F t))) = fun _ ↦ false := by
      funext t
      exact fieldIdealCode_eq_false.mpr rfl
    exact Prod.ext h1 (Prod.ext h2 h3)
  · simp only [hbot, ↓reduceDIte]
    exact mixedClass_decodeMixedCode hm₁_bot hm₂_bot hbot htop

/-- Singleton class code `b0Code`: `0` at `j : Fin m` and top everywhere else. -/
@[expose] def b0Code (n : ℕ) {m : ℕ} (k : ℕ) (j : Fin m) : MixedCode n m k :=
  (fun _ ↦ 2, Function.update (fun _ ↦ 2) j 0, fun _ ↦ true)

/-- Singleton class code `b1Code`: `1` at `j : Fin m` and top everywhere else. -/
@[expose] def b1Code (n : ℕ) {m : ℕ} (k : ℕ) (j : Fin m) : MixedCode n m k :=
  (fun _ ↦ 2, Function.update (fun _ ↦ 2) j 1, fun _ ↦ true)

/-- Singleton class code `dCode`: `false` at `t : Fin k` and top everywhere else. -/
@[expose] def dCode (n m : ℕ) {k : ℕ} (t : Fin k) : MixedCode n m k :=
  (fun _ ↦ 2, fun _ ↦ 2, Function.update (fun _ ↦ true) t false)

/-- `b0Code` is injective. -/
theorem b0Code_injective (n m k : ℕ) : Function.Injective (b0Code n (m := m) k) := by
  intro j₁ j₂ h
  have hj := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j₁
  by_contra hne
  simp [b0Code, Function.update_of_ne hne] at hj

/-- `b1Code` is injective. -/
theorem b1Code_injective (n m k : ℕ) : Function.Injective (b1Code n (m := m) k) := by
  intro j₁ j₂ h
  have hj := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j₁
  by_contra hne
  simp [b1Code, Function.update_of_ne hne] at hj

/-- `dCode` is injective. -/
theorem dCode_injective (n m k : ℕ) : Function.Injective (dCode n m (k := k)) := by
  intro t₁ t₂ h
  have ht := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) t₁
  by_contra hne
  simp [dCode, Function.update_of_ne hne] at ht

/-- `b0Code` lies in `validMixedCodes` for `2 ≤ n + m + k`. -/
theorem b0Code_mem_valid {n m k : ℕ} (h2 : 2 ≤ n + m + k) (j : Fin m) :
    b0Code n k j ∈ validMixedCodes n m k := by
  have htop : b0Code n k j ≠ topMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j
    simp [b0Code, topMixedCode] at this
  have hbot : b0Code n k j ≠ botMixedCode n m k := fun h ↦ by
    by_cases hn : 1 ≤ n
    · have := congrFun (congrArg Prod.fst h) ⟨0, hn⟩
      simp [b0Code, botMixedCode] at this
    · by_cases hk : 1 ≤ k
      · have := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) ⟨0, hk⟩
        simp [b0Code, botMixedCode] at this
      · have hm2 : 2 ≤ m := by omega
        have hex : ∃ j' : Fin m, j' ≠ j := by
          by_cases hj0 : j.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by simp [Fin.ext_iff, hj0] at e⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ by simp [Fin.ext_iff] at e; omega⟩
        obtain ⟨j', hj'⟩ := hex
        have := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j'
        simp [b0Code, botMixedCode, Function.update_of_ne hj'] at this
  unfold validMixedCodes
  by_cases hn : n = 0 <;> simp [hn, hbot, htop]

/-- `b1Code` lies in `validMixedCodes`. -/
theorem b1Code_mem_valid {n m k : ℕ} (j : Fin m) :
    b1Code n k j ∈ validMixedCodes n m k := by
  have htop : b1Code n k j ≠ topMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j
    simp [b1Code, topMixedCode] at this
  have hbot : b1Code n k j ≠ botMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) j
    simp [b1Code, botMixedCode] at this
  unfold validMixedCodes
  by_cases hn : n = 0 <;> simp [hn, hbot, htop]

/-- `dCode` lies in `validMixedCodes` for `2 ≤ n + m + k`. -/
theorem dCode_mem_valid {n m k : ℕ} (h2 : 2 ≤ n + m + k) (t : Fin k) :
    dCode n m t ∈ validMixedCodes n m k := by
  have htop : dCode n m t ≠ topMixedCode n m k := fun h ↦ by
    have := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) t
    simp [dCode, topMixedCode] at this
  have hbot : dCode n m t ≠ botMixedCode n m k := fun h ↦ by
    by_cases hn : 1 ≤ n
    · have := congrFun (congrArg Prod.fst h) ⟨0, hn⟩
      simp [dCode, botMixedCode] at this
    · by_cases hm : 1 ≤ m
      · have := congrFun (congrArg (Prod.fst ∘ Prod.snd) h) ⟨0, hm⟩
        simp [dCode, botMixedCode] at this
      · have hk2 : 2 ≤ k := by omega
        have hex : ∃ t' : Fin k, t' ≠ t := by
          by_cases ht0 : t.1 = 0
          · exact ⟨⟨1, by omega⟩, fun e ↦ by simp [Fin.ext_iff, ht0] at e⟩
          · exact ⟨⟨0, by omega⟩, fun e ↦ by simp [Fin.ext_iff] at e; omega⟩
        obtain ⟨t', ht'⟩ := hex
        have := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) t'
        simp [dCode, botMixedCode, Function.update_of_ne ht'] at this
  unfold validMixedCodes
  by_cases hn : n = 0 <;> simp [hn, hbot, htop]

/-- Prime-sum criterion against `b0Code`. -/
theorem codePrimeSum_b0Code_iff {n m k : ℕ} (j : Fin m) (c : MixedCode n m k) :
    codePrimeSum (b0Code n k j) c ↔ c.2.1 j = 1 := by
  unfold codePrimeSum b0Code
  constructor
  · rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j', hj', _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
    · simp [fin3_max_two_left_mixed] at hi
    · by_cases h : j' = j
      · subst h; simpa using hj'
      · simp [Function.update_of_ne h, fin3_max_two_left_mixed] at hj'
    · simp at ht
  · intro hcj
    right; left
    refine ⟨fun _ ↦ fin3_max_two_left_mixed _, ⟨j, by simp [hcj], fun j' hj' ↦ ?_⟩,
      fun _ ↦ by simp⟩
    simp [Function.update_of_ne hj', fin3_max_two_left_mixed]

/-- Prime-sum criterion against `b1Code`. -/
theorem codePrimeSum_b1Code_iff {n m k : ℕ} (j : Fin m) (c : MixedCode n m k) :
    codePrimeSum (b1Code n k j) c ↔ c.2.1 j ≠ 2 := by
  unfold codePrimeSum b1Code
  constructor
  · rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j', hj', _⟩, _⟩ | ⟨_, _, ⟨t, ⟨ht, _⟩, _⟩⟩)
    · simp [fin3_max_two_left_mixed] at hi
    · by_cases h : j' = j
      · subst h
        intro h2
        simp [h2] at hj'
      · simp [Function.update_of_ne h, fin3_max_two_left_mixed] at hj'
    · simp at ht
  · intro hcj
    right; left
    refine ⟨fun _ ↦ fin3_max_two_left_mixed _,
      ⟨j, by simp [max_eq_left (fin3_le_one_of_ne_two_mixed hcj)], fun j' hj' ↦ ?_⟩,
      fun _ ↦ by simp⟩
    simp [Function.update_of_ne hj', fin3_max_two_left_mixed]

/-- Prime-sum criterion against `dCode`. -/
theorem codePrimeSum_dCode_iff {n m k : ℕ} (t : Fin k) (c : MixedCode n m k) :
    codePrimeSum (dCode n m t) c ↔ c.2.2 t = false := by
  unfold codePrimeSum dCode
  constructor
  · rintro (⟨⟨i, hi, _⟩, _, _⟩ | ⟨_, ⟨j, hj, _⟩, _⟩ | ⟨_, _, ⟨t', ⟨ht1, ht2⟩, _⟩⟩)
    · simp [fin3_max_two_left_mixed] at hi
    · simp [fin3_max_two_left_mixed] at hj
    · by_cases h : t' = t
      · subst h; exact ht2
      · simp [Function.update_of_ne h] at ht1
  · intro hct
    right; right
    refine ⟨fun _ ↦ fin3_max_two_left_mixed _, fun _ ↦ fin3_max_two_left_mixed _,
      ⟨t, ⟨by simp, hct⟩, fun t' ht' ↦ by simp [Function.update_of_ne ht']⟩⟩

/-- Finite set of `b0Code` singleton classes. -/
@[expose] def b0CodeSet (n m k : ℕ) : Finset (MixedCode n m k) :=
  Finset.univ.image (b0Code n (m := m) k)

/-- Finite set of `b1Code` singleton classes. -/
@[expose] def b1CodeSet (n m k : ℕ) : Finset (MixedCode n m k) :=
  Finset.univ.image (b1Code n (m := m) k)

/-- Finite set of `dCode` singleton classes. -/
@[expose] def dCodeSet (n m k : ℕ) : Finset (MixedCode n m k) :=
  Finset.univ.image (dCode n m (k := k))

/-- Combined set of `2 * m + k` special singleton classes `B₀ ∪ B₁ ∪ D`. -/
@[expose] def specialCodes (n m k : ℕ) : Finset (MixedCode n m k) :=
  b0CodeSet n m k ∪ b1CodeSet n m k ∪ dCodeSet n m k

/-- Cardinality of `b0CodeSet`. -/
theorem card_b0CodeSet (n m k : ℕ) : (b0CodeSet n m k).card = m := by
  simp [b0CodeSet, Finset.card_image_of_injective _ (b0Code_injective n m k)]

/-- Cardinality of `b1CodeSet`. -/
theorem card_b1CodeSet (n m k : ℕ) : (b1CodeSet n m k).card = m := by
  simp [b1CodeSet, Finset.card_image_of_injective _ (b1Code_injective n m k)]

/-- Cardinality of `dCodeSet`. -/
theorem card_dCodeSet (n m k : ℕ) : (dCodeSet n m k).card = k := by
  simp [dCodeSet, Finset.card_image_of_injective _ (dCode_injective n m k)]

/-- Cardinality of `specialCodes n m k` is `2 * m + k`. -/
theorem card_specialCodes (n m k : ℕ) : (specialCodes n m k).card = 2 * m + k := by
  have hd01 : Disjoint (b0CodeSet n m k) (b1CodeSet n m k) := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    rcases Finset.mem_image.mp hc0 with ⟨j₀, _, rfl⟩
    rcases Finset.mem_image.mp hc1 with ⟨j₁, _, heq⟩
    have hj := congrFun (congrArg (Prod.fst ∘ Prod.snd) heq) j₀
    by_cases h : j₀ = j₁
    · subst h; simp [b0Code, b1Code] at hj
    · simp [b0Code, b1Code, Function.update_of_ne h] at hj
  have hd_d : Disjoint (b0CodeSet n m k ∪ b1CodeSet n m k) (dCodeSet n m k) := by
    rw [Finset.disjoint_left]
    intro c hc01 hcd
    rcases Finset.mem_image.mp hcd with ⟨t, _, rfl⟩
    rcases Finset.mem_union.mp hc01 with hc0 | hc1
    · rcases Finset.mem_image.mp hc0 with ⟨j, _, heq⟩
      have ht := congrFun (congrArg (Prod.snd ∘ Prod.snd) heq) t
      simp [b0Code, dCode] at ht
    · rcases Finset.mem_image.mp hc1 with ⟨j, _, heq⟩
      have ht := congrFun (congrArg (Prod.snd ∘ Prod.snd) heq) t
      simp [b1Code, dCode] at ht
  unfold specialCodes
  rw [Finset.card_union_of_disjoint hd_d, Finset.card_union_of_disjoint hd01,
    card_b0CodeSet, card_b1CodeSet, card_dCodeSet]
  omega

/-- `specialCodes n m k` is contained in `validMixedCodes n m k` whenever `2 ≤ n + m + k`. -/
theorem specialCodes_subset_valid {n m k : ℕ} (h2 : 2 ≤ n + m + k) :
    specialCodes n m k ⊆ validMixedCodes n m k := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc01 | hcd
  · rcases Finset.mem_union.mp hc01 with hc0 | hc1
    · rcases Finset.mem_image.mp hc0 with ⟨j, _, rfl⟩
      exact b0Code_mem_valid h2 j
    · rcases Finset.mem_image.mp hc1 with ⟨j, _, rfl⟩
      exact b1Code_mem_valid j
  · rcases Finset.mem_image.mp hcd with ⟨t, _, rfl⟩
    exact dCode_mem_valid h2 t

/-- Finiteness of `Ideal (MixedRing R₁ R₂ F)`. -/
theorem finite_ideal_mixedRing {n m k : ℕ}
    {R₁ : Fin n → Type*} [∀ i, CommRing (R₁ i)] [∀ i, IsArtinianRing (R₁ i)]
    [∀ i, IsLocalRing (R₁ i)] [∀ i, IsPrincipalIdealRing (R₁ i)]
    {R₂ : Fin m → Type*} [∀ j, CommRing (R₂ j)]
    (hu : ∀ j, HasUniqueNonTrivialIdeal (R₂ j))
    {F : Fin k → Type*} [∀ t, Field (F t)] :
    Finite (Ideal (MixedRing R₁ R₂ F)) := by
  have : ∀ i, Finite (Ideal (R₁ i)) := fun _ ↦ finite_ideal_of_isArtinianRing_local_pir
  have : ∀ j, Finite (Ideal (R₂ j)) := fun j ↦ (hu j).finite_ideal
  have : ∀ t, Finite (Ideal (F t)) := fun t ↦
    Finite.of_surjective (fun b : Bool ↦ if b then (⊤ : Ideal (F t)) else ⊥) fun I ↦ by
      rcases Ideal.eq_bot_or_top I with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  exact Finite.of_equiv _ (mixedIdealEquiv R₁ R₂ F).symm.toEquiv

end ValidCodes

end

end Papers.arxiv_2303_05931
