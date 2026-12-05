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

public import Papers.arxiv_2303_06320.Bisubmodular

/-!
# Nonemptiness, Integer Points, and Rationality of Bisubmodular Polyhedra

Formalization of nonemptiness, integer-point existence, and rational polyhedrality of bisubmodular
polyhedra from Yuni Iwamasa, *Characterizations of the set of integer points in an integral
bisubmodular polyhedron* (`arXiv:2303.06320v1`, Section 2):

1. **Generic coordinate elimination**: induction on `n : ℕ` for any ordered commutative ring `R`
   proving existence of `p : Fin n → R` satisfying `⟨p, x⟩ ≤ f x` for every `x : Fin n → SignType`.
2. **Nonemptiness and integrality**: `nonempty_bisubmodularPolyhedron`,
   `exists_mem_intBisubmodularPolyhedron`, and `nonempty_intBisubmodularPolyhedron`.
3. **Rational polyhedrality**: `isRationalPolyhedron_intBisubmodularPolyhedron` showing that
   `intBisubmodularPolyhedron f` is a `TauCeti.IsRationalPolyhedron` relative to
   `Pi.isIntegralLatticeInt V`.

## Main declarations

- `Papers.arxiv_2303_06320.nonempty_bisubmodularPolyhedron`.
- `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron`.
- `Papers.arxiv_2303_06320.nonempty_intBisubmodularPolyhedron`.
- `Papers.arxiv_2303_06320.isRationalPolyhedron_intBisubmodularPolyhedron`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (lines 284–295):
  `Papers.arxiv_2303_06320.nonempty_bisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.exists_mem_intBisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.nonempty_intBisubmodularPolyhedron`,
  `Papers.arxiv_2303_06320.isRationalPolyhedron_intBisubmodularPolyhedron`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

section Nonemptiness

private lemma fin_cons_vecSqcap {n : ℕ} (a b : SignType) (x y : Fin n → SignType) :
    vecSqcap (Fin.cons a x) (Fin.cons b y) = Fin.cons (signSqcap a b) (vecSqcap x y) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [vecSqcap_apply]

private lemma fin_cons_vecSqcup {n : ℕ} (a b : SignType) (x y : Fin n → SignType) :
    vecSqcup (Fin.cons a x) (Fin.cons b y) = Fin.cons (signSqcup a b) (vecSqcup x y) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [vecSqcup_apply]

private lemma fin_cons_dotProduct {R : Type*} [CommRing R] {n : ℕ} (r : R) (p : Fin n → R)
    (a : R) (y : Fin n → R) :
    Fin.cons r p ⬝ᵥ Fin.cons a y = r * a + p ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

private lemma choose_split_coord {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b : WithTop R} (h0 : (0 : WithTop R) ≤ a + b) :
    ∃ r : R, (r : WithTop R) ≤ a ∧ ((-r : R) : WithTop R) ≤ b := by
  cases a with
  | top =>
    cases b with
    | top => exact ⟨0, le_top, le_top⟩
    | coe b₀ => exact ⟨-b₀, le_top, WithTop.coe_le_coe.mpr (by simp)⟩
  | coe a₀ =>
    cases b with
    | top => exact ⟨a₀, WithTop.coe_le_coe.mpr le_rfl, le_top⟩
    | coe b₀ =>
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h0
      refine ⟨a₀, WithTop.coe_le_coe.mpr le_rfl, WithTop.coe_le_coe.mpr ?_⟩
      exact (neg_le_iff_add_nonneg').mpr h0

private lemma exists_mem_generic_fin {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] :
    ∀ {n : ℕ} (f : (Fin n → SignType) → WithTop R),
      f 0 = 0 →
      (∀ x y : Fin n → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y) →
      ∃ p : Fin n → R, ∀ x : Fin n → SignType,
        ((p ⬝ᵥ (fun i ↦ ((x i : ℤ) : R)) : R) : WithTop R) ≤ f x
  | 0, f, hf0, _ => by
    refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, hf0]
    simp
  | n + 1, f, hf0, hfsub => by
    let z₀ : Fin n → SignType := 0
    have hcons00 : Fin.cons (α := fun _ ↦ SignType) (0 : SignType) z₀ = 0 := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have hcap1n1 : vecSqcap (Fin.cons (α := fun _ ↦ SignType) (1 : SignType) z₀)
        (Fin.cons (α := fun _ ↦ SignType) (-1 : SignType) z₀) = 0 := by
      rw [fin_cons_vecSqcap, vecSqcap_idem, signSqcap_neg_self]; exact hcons00
    have hcup1n1 : vecSqcup (Fin.cons (α := fun _ ↦ SignType) (1 : SignType) z₀)
        (Fin.cons (α := fun _ ↦ SignType) (-1 : SignType) z₀) = 0 := by
      rw [fin_cons_vecSqcup, vecSqcup_zero_right, signSqcup_neg_self]; exact hcons00
    have hsum0 : (0 : WithTop R) ≤
        f (Fin.cons (α := fun _ ↦ SignType) 1 z₀) +
          f (Fin.cons (α := fun _ ↦ SignType) (-1) z₀) := by
      have h := hfsub (Fin.cons (α := fun _ ↦ SignType) 1 z₀)
        (Fin.cons (α := fun _ ↦ SignType) (-1) z₀)
      rw [hcap1n1, hcup1n1, hf0, add_zero] at h
      exact h
    obtain ⟨r, hr1, hrn1⟩ := choose_split_coord hsum0
    let shift : SignType → R := fun s ↦ -((s : ℤ) : R) * r
    let term : SignType → (Fin n → SignType) → WithTop R := fun s y ↦
      f (Fin.cons s y) + (shift s : WithTop R)
    let g : (Fin n → SignType) → WithTop R := fun y ↦
      min (term 0 y) (min (term 1 y) (term (-1) y))
    have hshift0 : shift 0 = 0 := by simp [shift]
    have hshift1 : shift 1 = -r := by simp [shift]
    have hshiftn1 : shift (-1) = r := by simp [shift]
    have hshift_add : ∀ a b : SignType,
        (shift (signSqcap a b) : WithTop R) + (shift (signSqcup a b) : WithTop R) =
          (shift a : WithTop R) + (shift b : WithTop R) := fun a b ↦ by
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
      cases a <;> cases b <;>
        simp [shift, signSqcap_def, signSqcup_def]
    have hg0 : g 0 = 0 := by
      have h0 : term 0 z₀ = 0 := by
        simp [term, hcons00, hf0, hshift0]
      have h1 : (0 : WithTop R) ≤ term 1 z₀ := by
        have h' := add_le_add hr1 (le_rfl : (shift 1 : WithTop R) ≤ (shift 1 : WithTop R))
        rw [← WithTop.coe_add, hshift1, add_neg_cancel, WithTop.coe_zero] at h'
        simpa [term, hshift1] using h'
      have hn1 : (0 : WithTop R) ≤ term (-1) z₀ := by
        have h' := add_le_add hrn1 (le_rfl : (shift (-1) : WithTop R) ≤ (shift (-1) : WithTop R))
        rw [← WithTop.coe_add, hshiftn1, neg_add_cancel, WithTop.coe_zero] at h'
        simpa [term, hshiftn1] using h'
      exact le_antisymm ((min_le_left _ _).trans h0.le) (le_min h0.ge (le_min h1 hn1))
    have hex_min : ∀ y : Fin n → SignType, ∃ a : SignType, g y = term a y := fun y ↦ by
      dsimp [g]
      rcases le_total (term 0 y) (min (term 1 y) (term (-1) y)) with h0 | h0
      · exact ⟨0, min_eq_left h0⟩
      · rw [min_eq_right h0]
        rcases le_total (term 1 y) (term (-1) y) with h1 | h1
        · exact ⟨1, min_eq_left h1⟩
        · exact ⟨-1, min_eq_right h1⟩
    have hle_g : ∀ a : SignType, ∀ y : Fin n → SignType, g y ≤ term a y := fun a y ↦ by
      dsimp [g]
      cases a with
      | zero => exact min_le_left _ _
      | pos => exact (min_le_right _ _).trans (min_le_left _ _)
      | neg => exact (min_le_right _ _).trans (min_le_right _ _)
    have hgsub : ∀ x y : Fin n → SignType, g (vecSqcap x y) + g (vecSqcup x y) ≤ g x + g y := by
      intro x y
      obtain ⟨a, ha⟩ := hex_min x
      obtain ⟨b, hb⟩ := hex_min y
      calc g (vecSqcap x y) + g (vecSqcup x y)
          ≤ term (signSqcap a b) (vecSqcap x y) + term (signSqcup a b) (vecSqcup x y) :=
            add_le_add (hle_g _ _) (hle_g _ _)
        _ = (f (vecSqcap (Fin.cons a x) (Fin.cons b y)) +
              f (vecSqcup (Fin.cons a x) (Fin.cons b y))) +
            ((shift (signSqcap a b) : WithTop R) + (shift (signSqcup a b) : WithTop R)) := by
            simp only [term, fin_cons_vecSqcap, fin_cons_vecSqcup]
            abel
        _ ≤ (f (Fin.cons a x) + f (Fin.cons b y)) +
            ((shift a : WithTop R) + (shift b : WithTop R)) := by
            rw [hshift_add a b]
            exact add_le_add (hfsub (Fin.cons a x) (Fin.cons b y)) le_rfl
        _ = g x + g y := by rw [ha, hb]; simp only [term]; abel
    obtain ⟨p', hp'⟩ := exists_mem_generic_fin g hg0 hgsub
    refine ⟨Fin.cons r p', fun z ↦ ?_⟩
    let a : SignType := z 0
    let y : Fin n → SignType := Fin.tail z
    have hz : z = Fin.cons a y := (Fin.cons_self_tail z).symm
    have hy : ((p' ⬝ᵥ (fun i ↦ ((y i : ℤ) : R)) : R) : WithTop R) ≤
        f z + (shift a : WithTop R) := by
      have h1 := (hp' y).trans (hle_g a y)
      dsimp only [term] at h1
      rwa [← hz] at h1
    have hdot : Fin.cons r p' ⬝ᵥ (fun i ↦ ((z i : ℤ) : R)) =
        r * ((a : ℤ) : R) + p' ⬝ᵥ (fun i ↦ ((y i : ℤ) : R)) := by
      have hz' : (fun i ↦ ((z i : ℤ) : R)) =
          Fin.cons ((a : ℤ) : R) (fun i ↦ ((y i : ℤ) : R)) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hz', fin_cons_dotProduct]
    rw [hdot]
    cases hfz : f z with
    | top => exact le_top
    | coe v =>
      rw [hfz, ← WithTop.coe_add, WithTop.coe_le_coe] at hy
      rw [WithTop.coe_le_coe]
      have hsh : r * ((a : ℤ) : R) + shift a = 0 := by simp [shift]; ring
      have h1 : r * ((a : ℤ) : R) + p' ⬝ᵥ (fun i ↦ ((y i : ℤ) : R)) ≤
          v + (r * ((a : ℤ) : R) + shift a) := by
        simpa [add_assoc, add_comm, add_left_comm] using
          add_le_add hy (le_rfl : r * ((a : ℤ) : R) ≤ r * ((a : ℤ) : R))
      rwa [hsh, add_zero] at h1

private lemma exists_mem_generic_fintype {V R : Type*} [Fintype V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (f : (V → SignType) → WithTop R) (hf0 : f 0 = 0)
    (hfsub : ∀ x y : V → SignType, f (vecSqcap x y) + f (vecSqcup x y) ≤ f x + f y) :
    ∃ p : V → R, ∀ x : V → SignType,
      ((p ⬝ᵥ (fun u ↦ ((x u : ℤ) : R)) : R) : WithTop R) ≤ f x := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f' : (Fin (Fintype.card V) → SignType) → WithTop R := fun y ↦ f (y ∘ e)
  have hf0' : f' 0 = 0 := by
    have h0 : (0 : Fin (Fintype.card V) → SignType) ∘ e = 0 := rfl
    simp [f', h0, hf0]
  have hfsub' : ∀ x y : Fin (Fintype.card V) → SignType,
      f' (vecSqcap x y) + f' (vecSqcup x y) ≤ f' x + f' y := fun x y ↦ by
    have h1 : (vecSqcap x y) ∘ e = vecSqcap (x ∘ e) (y ∘ e) := rfl
    have h2 : (vecSqcup x y) ∘ e = vecSqcup (x ∘ e) (y ∘ e) := rfl
    simp only [f', h1, h2]
    exact hfsub _ _
  obtain ⟨p', hp'⟩ := exists_mem_generic_fin f' hf0' hfsub'
  refine ⟨p' ∘ e, fun x ↦ ?_⟩
  have heq : (p' ∘ e) ⬝ᵥ (fun u ↦ ((x u : ℤ) : R)) =
      p' ⬝ᵥ (fun i ↦ (((x ∘ e.symm) i : ℤ) : R)) := by
    simpa [dotProduct] using Fintype.sum_equiv e
      (fun u ↦ p' (e u) * ((x u : ℤ) : R))
      (fun i ↦ p' i * (((x (e.symm i) : SignType) : ℤ) : R))
      fun u ↦ by simp
  rw [heq]
  have hmem := hp' (x ∘ e.symm)
  simpa [f', Function.comp_assoc] using hmem

/-- Every bisubmodular polyhedron `bisubmodularPolyhedron f` is nonempty. -/
theorem nonempty_bisubmodularPolyhedron {V : Type*} [Fintype V]
    {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f) :
    (bisubmodularPolyhedron f).Nonempty := by
  obtain ⟨p, hp⟩ := exists_mem_generic_fintype f hf.map_zero hf.submod
  refine ⟨p, fun x ↦ ?_⟩
  have hx : signVecReal x = fun u ↦ ((x u : ℤ) : ℝ) :=
    funext fun u ↦ by rw [signVecReal_apply, SignType.intCast_cast]
  rw [hx]
  exact hp x

/-- Every integral bisubmodular polyhedron `intBisubmodularPolyhedron f` contains at least one
integer lattice point `p : V → ℤ`. -/
theorem exists_mem_intBisubmodularPolyhedron {V : Type*} [Fintype V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    ∃ p : V → ℤ, Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f := by
  obtain ⟨p, hp⟩ := exists_mem_generic_fintype f hf.map_zero hf.submod
  refine ⟨p, mem_intBisubmodularPolyhedron_intCast_iff.mpr fun x ↦ ?_⟩
  have hx : signVecInt x = fun u ↦ (x u : ℤ) := funext fun u ↦ signVecInt_apply x u
  rw [hx]
  exact hp x

/-- Every integral bisubmodular polyhedron `intBisubmodularPolyhedron f` is nonempty. -/
theorem nonempty_intBisubmodularPolyhedron {V : Type*} [Fintype V]
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    (intBisubmodularPolyhedron f).Nonempty := by
  obtain ⟨p, hp⟩ := exists_mem_intBisubmodularPolyhedron hf
  exact ⟨_, hp⟩

/-- Every integral bisubmodular polyhedron `intBisubmodularPolyhedron f` is a rational polyhedron
for `Pi.isIntegralLatticeInt V`. -/
theorem isRationalPolyhedron_intBisubmodularPolyhedron {V : Type*} [Fintype V]
    (f : (V → SignType) → WithTop ℤ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt V) (intBisubmodularPolyhedron f) := by
  classical
  let S : Finset (V → SignType) := Finset.univ.filter fun x ↦ f x ≠ ⊤
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let A : Matrix (Fin (Fintype.card S)) V ℤ := Matrix.of fun i u ↦ ((e i).1 u : ℤ)
  let b : Fin (Fintype.card S) → ℤ := fun i ↦ (f (e i).1).untop (Finset.mem_filter.mp (e i).2).2
  have hP : intBisubmodularPolyhedron f =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
    ext p
    rw [mem_intBisubmodularPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro hp i
      have hx := hp (e i).1
      have hne : f (e i).1 ≠ ⊤ := (Finset.mem_filter.mp (e i).2).2
      have hf_eq : f (e i).1 = ((b i : ℤ) : WithTop ℤ) := (WithTop.coe_untop _ hne).symm
      rw [castIntBisubFun_apply, hf_eq, WithTop.map_coe, WithTop.coe_le_coe] at hx
      simpa [A, Matrix.mulVec, dotProduct, signVecReal_apply, mul_comm] using hx
    · intro hp x
      cases hfx : f x with
      | top => rw [castIntBisubFun_apply, hfx, WithTop.map_top]; exact le_top
      | coe c =>
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hfx]⟩
        let i : Fin (Fintype.card S) := e.symm ⟨x, hxS⟩
        have hi_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
        have hpi := hp i
        have hb : b i = c := by
          have h1 : (b i : WithTop ℤ) = f (e i).1 := WithTop.coe_untop _ _
          rw [hi_eq, hfx, WithTop.coe_eq_coe] at h1
          exact h1
        rw [castIntBisubFun_apply, hfx, WithTop.map_coe, WithTop.coe_le_coe]
        simpa [A, Matrix.mulVec, dotProduct, signVecReal_apply, hi_eq, hb, mul_comm] using hpi
  rw [hP]
  exact isRationalPolyhedron_int_halfspacePolyhedron A b

end Nonemptiness

end Papers.arxiv_2303_06320
