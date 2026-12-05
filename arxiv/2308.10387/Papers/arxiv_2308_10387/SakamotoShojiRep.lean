module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myungho Kim, SungSoon Kim, "Modified
   Ariki-Koike algebra and Yokounuma-Hecke like relations", arXiv:2308.10387,
   https://arxiv.org/abs/2308.10387, DOI: https://doi.org/10.1007/s10468-024-10286-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2308_10387.Defs

/-!
# Sakamoto-Shoji Representation and Linear Independence

This module constructs the Sakamoto-Shoji representation of the modified Ariki-Koike algebra
$\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$ on functions
$((\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)) \to R$ and proves the
$R$-linear independence of Shoji's family $\{t_1^{c_1} \cdots t_n^{c_n} T_w\}$.

## Main declarations

- `Papers.arxiv_2308_10387.RepIndex`: index set
  $(\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)$.
- `Papers.arxiv_2308_10387.regularRep`: $R$-algebra representation of $\mathcal{H}_{n,r}$ on
  `RepIndex r n → R`.
- `Papers.arxiv_2308_10387.tMonomial`, `Papers.arxiv_2308_10387.shojiBasisVec`: monomials
  $t_1^{c_1} \cdots t_n^{c_n}$ and Shoji basis elements $(t_1^{c_1} \cdots t_n^{c_n}) T_w$.
- `Papers.arxiv_2308_10387.linearIndependent_shojiBasisVec`: $R$-linear independence of
  `shojiBasisVec`.

## Source correspondence

- `arXiv:2308.10387`, Section 2, Theorem 2.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial TauCeti TauCeti.BraidGroup

section ShojiBasis

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- Index set $(\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)$ of Shoji's basis. -/
abbrev RepIndex (r n : ℕ) : Type :=
  (Fin n → Fin r) × Equiv.Perm (Fin n)

/-- Strict lexicographic comparison on `Fin r × Fin n` (with second coordinate reversed) used to
define the Sakamoto-Shoji representation: $(c_1, a_1) \prec (c_2, a_2)$ iff $c_1 < c_2$ or
($c_1 = c_2$ and $a_2 < a_1$). -/
private def zPairLt {r n : ℕ} (p₁ p₂ : Fin r × Fin n) : Prop :=
  p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₂.2 < p₁.2)

private instance instDecidableZPairLt {r n : ℕ} (p₁ p₂ : Fin r × Fin n) :
    Decidable (zPairLt p₁ p₂) := by
  unfold zPairLt
  infer_instance

private theorem zPairLt_irrefl {r n : ℕ} (p : Fin r × Fin n) : ¬zPairLt p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

private theorem zPairLt_trans {r n : ℕ} {p₁ p₂ p₃ : Fin r × Fin n}
    (h₁₂ : zPairLt p₁ p₂) (h₂₃ : zPairLt p₂ p₃) : zPairLt p₁ p₃ := by
  rcases h₁₂ with h1 | ⟨e1, h1⟩ <;> rcases h₂₃ with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h2 h1⟩

private theorem zPairLt_asymm {r n : ℕ} {p₁ p₂ : Fin r × Fin n} (h : zPairLt p₁ p₂) :
    ¬zPairLt p₂ p₁ := fun h' ↦ zPairLt_irrefl p₁ (zPairLt_trans h h')

private theorem zPairLt_trichotomy {r n : ℕ} {p₁ p₂ : Fin r × Fin n} (hne : p₁ ≠ p₂) :
    zPairLt p₁ p₂ ∨ zPairLt p₂ p₁ := by
  rcases lt_trichotomy p₁.1 p₂.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p₁.2 p₂.2 with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact absurd (Prod.ext h h2) hne
    · exact Or.inl (Or.inr ⟨h, h2⟩)
  · exact Or.inr (Or.inl h)

private def zAt {r n : ℕ} (x : RepIndex r n) (m : Fin n) : Fin r × Fin n :=
  (x.1 m, x.2⁻¹ m)

private theorem zAt_ne {r n : ℕ} (x : RepIndex r n) {m₁ m₂ : Fin n} (h : m₁ ≠ m₂) :
    zAt x m₁ ≠ zAt x m₂ := by
  intro heq
  exact h (x.2⁻¹.injective (congrArg Prod.snd heq))

private def repSwap {r n : ℕ} (j : Fin (n - 1)) (x : RepIndex r n) : RepIndex r n :=
  (x.1 ∘ transposition j, transposition j * x.2)

private theorem repSwap_involutive {r n : ℕ} (j : Fin (n - 1)) (x : RepIndex r n) :
    repSwap j (repSwap j x) = x := by
  rcases x with ⟨k, w⟩
  apply Prod.ext
  · funext m
    change k (transposition j (transposition j m)) = k m
    have := Equiv.Perm.mul_apply (transposition j) (transposition j) m
    rw [transposition_mul_self] at this
    exact congrArg k this.symm
  · dsimp only [repSwap]
    rw [← mul_assoc, transposition_mul_self, one_mul]

private theorem zAt_repSwap {r n : ℕ} (j : Fin (n - 1)) (x : RepIndex r n) (m : Fin n) :
    zAt (repSwap j x) m = zAt x (transposition j m) := by
  rcases x with ⟨k, w⟩
  apply Prod.ext
  · rfl
  · change (transposition j * w)⁻¹ m = w⁻¹ (transposition j m)
    rw [mul_inv_rev]
    have hinv : (transposition j)⁻¹ = transposition j :=
      inv_eq_iff_mul_eq_one.mpr (transposition_mul_self j)
    rw [hinv]
    rfl

private theorem repSwap_comm {r n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (x : RepIndex r n) :
    repSwap i (repSwap j x) = repSwap j (repSwap i x) := by
  rcases x with ⟨k, w⟩
  have hcomm := transposition_mul_transposition_comm h
  apply Prod.ext
  · funext m
    change k ((transposition j * transposition i) m) = k ((transposition i * transposition j) m)
    rw [hcomm]
  · dsimp only [repSwap]
    rw [← mul_assoc, ← mul_assoc, hcomm]

private theorem repSwap_braid {r n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j)
    (x : RepIndex r n) :
    repSwap i (repSwap j (repSwap i x)) = repSwap j (repSwap i (repSwap j x)) := by
  rcases x with ⟨k, w⟩
  have hbr := transposition_braid (Or.inl h)
  apply Prod.ext
  · funext m
    change k ((transposition i * transposition j * transposition i) m) =
      k ((transposition j * transposition i * transposition j) m)
    rw [hbr]
  · dsimp only [repSwap]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hbr]

private theorem end_ext {X : Type*} {L₁ L₂ : Module.End R (X → R)}
    (h : ∀ (f : X → R) (x : X), L₁ f x = L₂ f x) : L₁ = L₂ :=
  LinearMap.ext fun f ↦ funext (h f)

/-- Diagonal operator $\hat{t}_i$ on $((\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times
\mathfrak{S}(n)) \to R$ multiplying at $(k, w)$ by $u_{k_i}$. -/
private def repGen_t (u : Fin r → R) (i : Fin n) :
    Module.End R (RepIndex r n → R) where
  toFun f x := u (x.1 i) * f x
  map_add' f g := funext fun x ↦ by simp [mul_add]
  map_smul' c f := funext fun x ↦ by simp [smul_eq_mul, mul_left_comm]

/-- Operator $\hat{T}_j$ on $((\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)) \to R$
implementing the Sakamoto-Shoji action. -/
private def repGen_T (q : Rˣ) (r : ℕ) (j : Fin (n - 1)) :
    Module.End R (RepIndex r n → R) where
  toFun f x :=
    f (repSwap j x) +
      (if zPairLt (zAt x (strand j)) (zAt x (strandSucc j)) then (q : R) - ↑q⁻¹ else 0) * f x
  map_add' f g := funext fun x ↦ by simp only [Pi.add_apply]; ring
  map_smul' c f := funext fun x ↦ by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

private theorem repGen_t_apply (u : Fin r → R) (i : Fin n) (f : RepIndex r n → R)
    (x : RepIndex r n) :
    repGen_t u i f x = u (x.1 i) * f x :=
  rfl

private theorem repGen_T_apply (q : Rˣ) (j : Fin (n - 1)) (f : RepIndex r n → R)
    (x : RepIndex r n) :
    repGen_T q r j f x =
      f (repSwap j x) +
        (if zPairLt (zAt x (strand j)) (zAt x (strandSucc j)) then (q : R) - ↑q⁻¹ else 0) *
          f x :=
  rfl

private theorem aeval_repGen_t_apply (u : Fin r → R) (i : Fin n) (P : R[X])
    (f : RepIndex r n → R) (x : RepIndex r n) :
    (Polynomial.aeval (repGen_t u i) P) f x = P.eval (u (x.1 i)) * f x := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, Polynomial.eval_add, ih₁, ih₂, add_mul]
  | monomial m c =>
    have hpow : ∀ d : ℕ, ((repGen_t u i ^ d) f) x = u (x.1 i) ^ d * f x := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', mul_apply_eq_comp, repGen_t_apply, ih, pow_succ', mul_assoc]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, hpow, ← mul_assoc]

/-- Abstract 3-strand Hecke braid helper on a function space `X → R`. -/
private theorem braid_helper {X Z : Type*} (ltZ : Z → Z → Prop) [DecidableRel ltZ]
    (hirrefl : ∀ z, ¬ltZ z z)
    (htrans : ∀ {z₁ z₂ z₃}, ltZ z₁ z₂ → ltZ z₂ z₃ → ltZ z₁ z₃)
    (htrich : ∀ {z₁ z₂}, z₁ ≠ z₂ → ltZ z₁ z₂ ∨ ltZ z₂ z₁)
    (τ₁ τ₂ : X → X)
    (hτ₁ : ∀ x, τ₁ (τ₁ x) = x) (hτ₂ : ∀ x, τ₂ (τ₂ x) = x)
    (hbr : ∀ x, τ₁ (τ₂ (τ₁ x)) = τ₂ (τ₁ (τ₂ x)))
    (z₁ z₂ z₃ : X → Z)
    (hne₁₂ : ∀ x, z₁ x ≠ z₂ x) (hne₂₃ : ∀ x, z₂ x ≠ z₃ x) (hne₁₃ : ∀ x, z₁ x ≠ z₃ x)
    (hzτ₁ : ∀ x, z₁ (τ₁ x) = z₂ x ∧ z₂ (τ₁ x) = z₁ x ∧ z₃ (τ₁ x) = z₃ x)
    (hzτ₂ : ∀ x, z₁ (τ₂ x) = z₁ x ∧ z₂ (τ₂ x) = z₃ x ∧ z₃ (τ₂ x) = z₂ x)
    (δ : R) (f : X → R) (x : X) :
    let L₁ : (X → R) → (X → R) := fun g y ↦ g (τ₁ y) + (if ltZ (z₁ y) (z₂ y) then δ else 0) * g y
    let L₂ : (X → R) → (X → R) := fun g y ↦ g (τ₂ y) + (if ltZ (z₂ y) (z₃ y) then δ else 0) * g y
    L₁ (L₂ (L₁ f)) x = L₂ (L₁ (L₂ f)) x := by
  intro L₁ L₂
  have hasym : ∀ {a b}, ltZ a b → ¬ltZ b a := fun h₁ h₂ ↦ hirrefl _ (htrans h₁ h₂)
  dsimp only [L₁, L₂]
  simp only [(hzτ₁ _).1, (hzτ₁ _).2.1, (hzτ₁ _).2.2, (hzτ₂ _).1, (hzτ₂ _).2.1, (hzτ₂ _).2.2,
    hτ₁, hτ₂, hbr]
  rcases htrich (hne₁₂ x) with h12 | h21 <;>
    rcases htrich (hne₂₃ x) with h23 | h32 <;>
    rcases htrich (hne₁₃ x) with h13 | h31
  · have := hasym h12; have := hasym h23; have := hasym h13; split_ifs; ring
  · exact absurd (htrans h12 h23) (hasym h31)
  · have := hasym h12; have := hasym h32; have := hasym h13; split_ifs; ring
  · have := hasym h12; have := hasym h32; have := hasym h31; split_ifs; ring
  · have := hasym h21; have := hasym h23; have := hasym h13; split_ifs; ring
  · have := hasym h21; have := hasym h23; have := hasym h31; split_ifs; ring
  · exact absurd (htrans h32 h21) (hasym h13)
  · have := hasym h21; have := hasym h32; have := hasym h31; split_ifs; ring

private theorem repGen_quad (q : Rˣ) (j : Fin (n - 1)) :
    (repGen_T (R := R) q r j - algebraMap R _ (q : R)) *
      (repGen_T (R := R) q r j + algebraMap R _ (↑q⁻¹ : R)) = 0 := by
  refine end_ext fun f x ↦ ?_
  have hsq : (repGen_T (R := R) q r j * repGen_T (R := R) q r j) f x =
      ((q : R) - ↑q⁻¹) * repGen_T (R := R) q r j f x + f x := by
    simp only [mul_apply_eq_comp, repGen_T_apply, zAt_repSwap, transposition_apply_strand,
      transposition_apply_strandSucc, repSwap_involutive]
    rcases zPairLt_trichotomy (zAt_ne x (strand_ne_strandSucc j)) with hlt | hgt
    · have := zPairLt_asymm hlt; split_ifs; ring
    · have := zPairLt_asymm hgt; split_ifs; ring
  have hcalc :
      ((repGen_T (R := R) q r j - algebraMap R _ (q : R)) *
        (repGen_T (R := R) q r j + algebraMap R _ (↑q⁻¹ : R))) f x =
      (repGen_T (R := R) q r j * repGen_T (R := R) q r j) f x -
        ((q : R) - ↑q⁻¹) * repGen_T (R := R) q r j f x - (q : R) * (↑q⁻¹ : R) * f x := by
    simp only [mul_add, sub_mul, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      Module.algebraMap_end_apply, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, hsq, Units.mul_inv, LinearMap.zero_apply, Pi.zero_apply]
  ring

private theorem repGen_cyclotomic (u : Fin r → R) (i : Fin n) :
    ((List.finRange r).map fun m ↦ repGen_t u i - algebraMap R _ (u m)).prod = 0 := by
  refine end_ext fun f x ↦ ?_
  have hmem : x.1 i ∈ List.finRange r := List.mem_finRange (x.1 i)
  have hprod : ∀ l : List (Fin r),
      ((l.map fun m ↦ repGen_t u i - algebraMap R _ (u m)).prod) f x =
        ((l.map fun m ↦ u (x.1 i) - u m).prod) * f x := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
        Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repGen_t_apply, ih]
      ring
  rw [hprod]
  have hzero : ((List.finRange r).map fun m ↦ u (x.1 i) - u m).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨x.1 i, hmem, sub_self _⟩)
  simp [hzero]

private theorem repGen_braid (q : Rˣ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    repGen_T (R := R) q r i * repGen_T q r j * repGen_T q r i =
      repGen_T q r j * repGen_T q r i * repGen_T q r j := by
  refine end_ext fun f x ↦ ?_
  have hmid : strand j = strandSucc i := strand_eq_strandSucc_of_succ h
  have h12 : strand i ≠ strandSucc i := strand_ne_strandSucc i
  have h23 : strandSucc i ≠ strandSucc j := hmid ▸ strand_ne_strandSucc j
  have h13 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ h
  have hti3 : transposition i (strandSucc j) = strandSucc j := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm
  have htj1 : transposition j (strand i) = strand i := by
    rw [transposition_eq_swap, hmid]
    exact Equiv.swap_apply_of_ne_of_ne h12 h13
  simp only [mul_apply_eq_comp, repGen_T_apply, hmid]
  exact braid_helper zPairLt zPairLt_irrefl zPairLt_trans zPairLt_trichotomy
    (repSwap i) (repSwap j) (repSwap_involutive i) (repSwap_involutive j) (repSwap_braid h)
    (fun y ↦ zAt y (strand i)) (fun y ↦ zAt y (strandSucc i)) (fun y ↦ zAt y (strandSucc j))
    (fun y ↦ zAt_ne y h12) (fun y ↦ zAt_ne y h23) (fun y ↦ zAt_ne y h13)
    (fun y ↦ ⟨by rw [zAt_repSwap, transposition_apply_strand],
      by rw [zAt_repSwap, transposition_apply_strandSucc],
      by rw [zAt_repSwap, hti3]⟩)
    (fun y ↦ ⟨by rw [zAt_repSwap, htj1],
      by rw [zAt_repSwap, ← hmid, transposition_apply_strand],
      by rw [zAt_repSwap, transposition_apply_strandSucc, hmid]⟩)
    ((q : R) - ↑q⁻¹) f x

private theorem repGen_T_comm (q : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    repGen_T (R := R) q r i * repGen_T q r j = repGen_T q r j * repGen_T q r i := by
  refine end_ext fun f x ↦ ?_
  have hnodup := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  rcases hnodup with ⟨⟨_, h13, h14⟩, ⟨h23, h24⟩, _, _⟩
  have hti3 : transposition i (strand j) = strand j := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h13) (Ne.symm h23)
  have hti4 : transposition i (strandSucc j) = strandSucc j := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h14) (Ne.symm h24)
  have htj1 : transposition j (strand i) = strand i := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne h13 h14
  have htj2 : transposition j (strandSucc i) = strandSucc i := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne h23 h24
  simp only [mul_apply_eq_comp, repGen_T_apply, zAt_repSwap, hti3, hti4, htj1, htj2,
    repSwap_comm h]
  ring

private theorem repGen_T_t_succ (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (j : Fin (n - 1)) :
    repGen_T q r j * repGen_t u (strandSucc j) =
      repGen_t u (strand j) * repGen_T q r j +
        (↑(hΔ.unit ^ 2)⁻¹ : R) •
          ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
            ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
              (Polynomial.aeval (repGen_t u (strand j)) (interpPoly u hΔ c₁) *
                Polynomial.aeval (repGen_t u (strandSucc j)) (interpPoly u hΔ c₂)) := by
  refine end_ext fun f x ↦ ?_
  have hswap2 : (repSwap j x).1 (strandSucc j) = x.1 (strand j) := by
    change x.1 (transposition j (strandSucc j)) = x.1 (strand j)
    rw [transposition_apply_strandSucc]
  have hlhs :
      (repGen_T q r j * repGen_t u (strandSucc j)) f x -
        (repGen_t u (strand j) * repGen_T q r j) f x =
      (if x.1 (strand j) < x.1 (strandSucc j) then
        (u (x.1 (strandSucc j)) - u (x.1 (strand j))) * ((q : R) - ↑q⁻¹) * f x else 0) := by
    simp only [mul_apply_eq_comp, repGen_T_apply, repGen_t_apply]
    rw [hswap2]
    by_cases heq : x.1 (strand j) = x.1 (strandSucc j)
    · simp only [heq, lt_irrefl, ↓reduceIte]
      ring
    · have hziff : zPairLt (zAt x (strand j)) (zAt x (strandSucc j)) ↔
          x.1 (strand j) < x.1 (strandSucc j) := by
        unfold zPairLt zAt
        simp [heq]
      by_cases hlt : x.1 (strand j) < x.1 (strandSucc j)
      · have hz := hziff.mpr hlt
        simp only [hz, hlt, ↓reduceIte]
        ring
      · have hnz : ¬zPairLt (zAt x (strand j)) (zAt x (strandSucc j)) := fun hz ↦ hlt (hziff.mp hz)
        simp only [hnz, hlt, ↓reduceIte]
        ring
  have hrhs :
      ((↑(hΔ.unit ^ 2)⁻¹ : R) •
        ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
          ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
            (Polynomial.aeval (repGen_t u (strand j)) (interpPoly u hΔ c₁) *
              Polynomial.aeval (repGen_t u (strandSucc j)) (interpPoly u hΔ c₂))) f x =
      (if x.1 (strand j) < x.1 (strandSucc j) then
        (u (x.1 (strandSucc j)) - u (x.1 (strand j))) * ((q : R) - ↑q⁻¹) * f x else 0) := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_apply_eq_comp, aeval_repGen_t_apply, eval_interpPoly]
    rw [Finset.sum_eq_single (x.1 (strand j))]
    · simp only [↓reduceIte]
      by_cases hlt : x.1 (strand j) < x.1 (strandSucc j)
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (x.1 (strandSucc j))]
        · simp only [↓reduceIte]
          have hunit : (↑(hΔ.unit ^ 2)⁻¹ : R) * (vandermondeDet u * vandermondeDet u) = 1 := by
            have hspec : ((hΔ.unit ^ 2 : Rˣ) : R) = vandermondeDet u * vandermondeDet u := by
              rw [Units.val_pow_eq_pow_val, sq, IsUnit.unit_spec]
            rw [← hspec, Units.inv_mul]
          calc
            (↑(hΔ.unit ^ 2)⁻¹ : R) *
                ((u (x.1 (strandSucc j)) - u (x.1 (strand j))) * ((q : R) - ↑q⁻¹) *
                  (vandermondeDet u * (vandermondeDet u * f x))) =
              ((↑(hΔ.unit ^ 2)⁻¹ : R) * (vandermondeDet u * vandermondeDet u)) *
                ((u (x.1 (strandSucc j)) - u (x.1 (strand j))) * ((q : R) - ↑q⁻¹) * f x) := by
              ring
            _ = (u (x.1 (strandSucc j)) - u (x.1 (strand j))) * ((q : R) - ↑q⁻¹) * f x := by
              rw [hunit, one_mul]
        · intro c₂ _ hc₂
          simp only [hc₂, ↓reduceIte, zero_mul, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_Ioi.mpr hlt) hmem
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_zero, mul_zero]
        intro c₂ hc₂
        have hne : c₂ ≠ x.1 (strandSucc j) := fun heq ↦ hlt (heq ▸ Finset.mem_Ioi.mp hc₂)
        simp only [hne, ↓reduceIte, zero_mul, mul_zero]
    · intro c₁ _ hc₁
      rw [Finset.sum_eq_zero]
      intro c₂ _
      simp only [hc₁, ↓reduceIte, zero_mul, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have := sub_eq_iff_eq_add'.mp (hlhs.trans hrhs.symm)
  simpa [LinearMap.add_apply, Pi.add_apply] using this

private theorem repGen_T_t_self (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (j : Fin (n - 1)) :
    repGen_T q r j * repGen_t u (strand j) =
      repGen_t u (strandSucc j) * repGen_T q r j -
        (↑(hΔ.unit ^ 2)⁻¹ : R) •
          ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
            ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
              (Polynomial.aeval (repGen_t u (strand j)) (interpPoly u hΔ c₁) *
                Polynomial.aeval (repGen_t u (strandSucc j)) (interpPoly u hΔ c₂)) := by
  refine end_ext fun f x ↦ ?_
  have hsum :
      (repGen_T (R := R) q r j * (repGen_t u (strand j) + repGen_t u (strandSucc j))) f x =
        ((repGen_t u (strand j) + repGen_t u (strandSucc j)) * repGen_T q r j) f x := by
    have hs1 : (repSwap j x).1 (strand j) = x.1 (strandSucc j) := by
      change x.1 (transposition j (strand j)) = x.1 (strandSucc j)
      rw [transposition_apply_strand]
    have hs2 : (repSwap j x).1 (strandSucc j) = x.1 (strand j) := by
      change x.1 (transposition j (strandSucc j)) = x.1 (strand j)
      rw [transposition_apply_strandSucc]
    simp only [mul_apply_eq_comp, LinearMap.add_apply, Pi.add_apply, repGen_T_apply, repGen_t_apply]
    rw [hs1, hs2]
    ring
  have hsucc_x := congrFun (LinearMap.congr_fun (repGen_T_t_succ q u hΔ j) f) x
  simp only [mul_add, add_mul, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply] at hsum hsucc_x ⊢
  linear_combination hsum - hsucc_x

/-- Faithful Sakamoto-Shoji representation of $\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$ on
$((\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)) \to R$. -/
noncomputable def regularRep (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    ModifiedArikiKoikeAlgebra R q u hΔ n →ₐ[R] Module.End R (RepIndex r n → R) :=
  lift (q := q) (u := u) (hΔ := hΔ) (repGen_t u) (repGen_T q r)
    (repGen_quad q)
    (repGen_cyclotomic u)
    (fun h ↦ repGen_braid q h)
    (fun h ↦ repGen_T_comm q h)
    (fun i j ↦ end_ext fun f x ↦ by simp only [mul_apply_eq_comp, repGen_t_apply]; ring)
    (fun {j m} hm₁ hm₂ ↦ end_ext fun f x ↦ by
      have hsm : (repSwap j x).1 m = x.1 m := by
        change x.1 (transposition j m) = x.1 m
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hm₁ hm₂]
      simp only [mul_apply_eq_comp, repGen_T_apply, repGen_t_apply, hsm]
      ring)
    (repGen_T_t_succ q u hΔ)
    (repGen_T_t_self q u hΔ)

@[simp]
theorem regularRep_t_apply (i : Fin n) (f : RepIndex r n → R) (x : RepIndex r n) :
    regularRep q u hΔ n (t q u hΔ i) f x = u (x.1 i) * f x := by
  rw [regularRep, lift_t, repGen_t_apply]

private theorem regularRep_T_apply (j : Fin (n - 1)) (f : RepIndex r n → R) (x : RepIndex r n) :
    regularRep q u hΔ n (T q u hΔ j) f x =
      f (repSwap j x) +
        (if zPairLt (zAt x (strand j)) (zAt x (strandSucc j)) then (q : R) - ↑q⁻¹ else 0) *
          f x := by
  rw [regularRep, lift_T, repGen_T_apply]

@[simp]
theorem regularRep_polyEvalHom_apply (P : MvPolynomial (Fin n) R) (f : RepIndex r n → R)
    (x : RepIndex r n) :
    regularRep q u hΔ n (polyEvalHom q u hΔ n P) f x =
      MvPolynomial.aeval (u ∘ x.1) P * f x := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [polyEvalHom_C, AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂, add_mul]
  | mul_X p i ih =>
    have hmul : polyEvalHom q u hΔ n p * t q u hΔ i = t q u hΔ i * polyEvalHom q u hΔ n p :=
      mul_comm_of_mem_polySubalgebra (polyEvalHom_mem_polySubalgebra p) (t_mem_polySubalgebra i)
    rw [map_mul, polyEvalHom_X, hmul, map_mul, mul_apply_eq_comp, regularRep_t_apply, ih,
      map_mul, MvPolynomial.aeval_X, Function.comp_apply]
    ring

/-- Test vector $\Omega(k, v) = \delta_{v, 1}$ in `RepIndex r n → R`. -/
private def repOmega : RepIndex r n → R :=
  fun x ↦ if x.2 = 1 then 1 else 0

private theorem regularRep_Tw_repOmega_of_length_le {w v : Equiv.Perm (Fin n)}
    (hl : (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length v)
    (k : Fin n → Fin r) :
    regularRep q u hΔ n (Tw q u hΔ w) repOmega (k, v) = if v = w then 1 else 0 := by
  let cs := permCoxeterSystem n
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  induction ω generalizing v k with
  | nil =>
    simp [repOmega]
  | cons j ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hlen_cons : cs.length (cs.wordProd (j :: ω)) = cs.length (cs.wordProd ω) + 1 := by
      rw [hω, hω', List.length_cons]
    have hlt_v : cs.length (cs.wordProd ω) < cs.length v := by
      change cs.length (cs.wordProd (j :: ω)) ≤ cs.length v at hl
      omega
    have hne_v : v ≠ cs.wordProd ω := fun heq ↦ by
      rw [heq] at hlt_v
      exact lt_irrefl _ hlt_v
    have hle_sjv : cs.length (cs.wordProd ω) ≤ cs.length (transposition j * v) := by
      have hv_eq : v = cs.simple j * (transposition j * v) := by
        rw [permCoxeterSystem_simple, ← mul_assoc, transposition_mul_self, one_mul]
      have htri := cs.length_mul_le (cs.simple j) (transposition j * v)
      rw [← hv_eq, cs.length_simple] at htri
      omega
    rw [Tw_wordProd hω, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp,
      ← Tw_wordProd hω', regularRep_T_apply, repSwap]
    dsimp only
    rw [ih (k ∘ transposition j) hω' hle_sjv, ih k hω' hlt_v.le]
    simp only [hne_v, ↓reduceIte, mul_zero, add_zero, cs.wordProd_cons]
    dsimp only [cs]
    rw [permCoxeterSystem_simple]
    have heq_iff : (transposition j * v = (permCoxeterSystem n).wordProd ω) ↔
        (v = transposition j * (permCoxeterSystem n).wordProd ω) :=
      ⟨fun h ↦ by rw [← h, ← mul_assoc, transposition_mul_self, one_mul],
        fun h ↦ by rw [h, ← mul_assoc, transposition_mul_self, one_mul]⟩
    by_cases hv : v = transposition j * (permCoxeterSystem n).wordProd ω
    · rw [heq_iff.mpr hv, hv]; simp
    · have hnv : transposition j * v ≠ (permCoxeterSystem n).wordProd ω :=
        fun h ↦ hv (heq_iff.mp h)
      simp only [hv, hnv, ↓reduceIte]

/-- Multivariate Vandermonde injectivity: if $\sum_c \alpha_c \prod_{i=1}^n u_{k_i}^{c_i} = 0$ for
all $k \in [1, r]^n$ and $\Delta \in R^\times$, then $\alpha = 0$. -/
private theorem eq_zero_of_sum_prod_pow_eq_zero {u : Fin r → R} (hΔ : IsUnit (vandermondeDet u)) :
    ∀ {m : ℕ} {α : (Fin m → Fin r) → R},
      (∀ k : Fin m → Fin r, ∑ c : Fin m → Fin r, α c * ∏ i : Fin m, u (k i) ^ (c i : ℕ) = 0) →
      α = 0
  | 0, α, h => by
    funext c
    have hc : c = default := Subsingleton.elim _ _
    subst hc
    have h0 := h default
    simpa [Fintype.univ_ofSubsingleton (default : Fin 0 → Fin r)] using h0
  | m + 1, α, h => by
    have hcons : ∀ (c₀ : Fin r) (c' : Fin m → Fin r), α (Fin.cons c₀ c') = 0 := by
      have hvec : ∀ (k' : Fin m → Fin r) (c₀ : Fin r),
          ∑ c' : Fin m → Fin r, α (Fin.cons c₀ c') * ∏ i : Fin m, u (k' i) ^ (c' i : ℕ) = 0 := by
        intro k'
        let v : Fin r → R := fun c₀ ↦
          ∑ c' : Fin m → Fin r, α (Fin.cons c₀ c') * ∏ i : Fin m, u (k' i) ^ (c' i : ℕ)
        suffices v = 0 from fun c₀ ↦ congrFun this c₀
        apply vandermonde_mulVec_eq_zero hΔ
        ext k₀
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, v]
        let kfull : Fin (m + 1) → Fin r := Fin.cons k₀ k'
        rw [← h kfull]
        let g : (Fin (m + 1) → Fin r) → R :=
          fun c ↦ α c * ∏ i : Fin (m + 1), u (kfull i) ^ (c i : ℕ)
        have hbij := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin r)) g
        rw [← hbij, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        have hp : Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin r) (c₀, c') = Fin.cons c₀ c' := rfl
        dsimp only [g, kfull]
        rw [hp, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      intro c₀ c'
      have hα₀ := eq_zero_of_sum_prod_pow_eq_zero hΔ
        (α := fun d : Fin m → Fin r ↦ α (Fin.cons c₀ d))
        (fun k' ↦ hvec k' c₀)
      exact congrFun hα₀ c'
    funext c
    rw [← Fin.cons_self_tail c]
    exact hcons _ _

/-- Monomial $t_1^{c_1} \cdots t_n^{c_n} \in \mathcal{H}_{n,r}$ for $c : \mathrm{Fin}\ n \to
\mathrm{Fin}\ r$. -/
noncomputable def tMonomial (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (c : Fin n → Fin r) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  polyEvalHom q u hΔ n (∏ i : Fin n, MvPolynomial.X i ^ (c i : ℕ))

theorem tMonomial_def (c : Fin n → Fin r) :
    tMonomial q u hΔ c = polyEvalHom q u hΔ n (∏ i : Fin n, MvPolynomial.X i ^ (c i : ℕ)) := by
  rfl

theorem tMonomial_mem_polySubalgebra (c : Fin n → Fin r) :
    tMonomial q u hΔ c ∈ polySubalgebra q u hΔ n :=
  polyEvalHom_mem_polySubalgebra _

@[simp]
theorem tMonomial_zero [NeZero r] :
    tMonomial (R := R) q u hΔ (fun _ : Fin n ↦ (0 : Fin r)) = 1 := by
  simp [tMonomial_def]

theorem tMonomial_eq_list_prod (c : Fin n → Fin r) :
    tMonomial q u hΔ c = ((List.finRange n).map fun i ↦ t q u hΔ i ^ (c i : ℕ)).prod := by
  have hfin : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (c i : ℕ)) =
      ((List.finRange n).map fun i ↦
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (c i : ℕ)).prod := by
    rw [← List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext i
    simp
  rw [tMonomial_def, hfin, map_list_prod, List.map_map]
  congr 2
  ext i
  simp

/-- Shoji basis element $(t_1^{c_1} \cdots t_n^{c_n}) T_w \in \mathcal{H}_{n,r}$ indexed by
$(c, w) \in (\mathrm{Fin}\ n \to \mathrm{Fin}\ r) \times \mathfrak{S}(n)$. -/
noncomputable def shojiBasisVec (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (x : RepIndex r n) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  tMonomial q u hΔ x.1 * Tw q u hΔ x.2

theorem shojiBasisVec_def (x : RepIndex r n) :
    shojiBasisVec q u hΔ x = tMonomial q u hΔ x.1 * Tw q u hΔ x.2 := by
  rfl

/-- Any linear combination of Shoji's elements annihilated by `regularRep` has zero
coefficients. -/
theorem eq_zero_of_regularRep_linearCombination_eq_zero {l : RepIndex r n →₀ R}
    (hl : regularRep q u hΔ n
      ((Finsupp.linearCombination R (shojiBasisVec (R := R) q u hΔ (n := n))) l) = 0) :
    l = 0 := by
  classical
  by_contra hne
  obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
    Finset.exists_max_image l.support (fun x ↦ (permCoxeterSystem n).length x.2)
      (Finsupp.support_nonempty_iff.mpr hne)
  let w₀ := x₀.2
  have hvanish : ∀ k : Fin n → Fin r,
      ∑ c : Fin n → Fin r, l (c, w₀) * ∏ i : Fin n, u (k i) ^ (c i : ℕ) = 0 := by
    intro k
    have happly := congrFun (LinearMap.congr_fun hl repOmega) (k, w₀)
    rw [LinearMap.zero_apply, Pi.zero_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_apply] at happly
    have hfilter :
        ∑ x ∈ l.support,
            regularRep q u hΔ n (l x • shojiBasisVec q u hΔ x) repOmega (k, w₀) =
          ∑ x ∈ l.support.filter (fun x ↦ x.2 = w₀),
            l x * ∏ i : Fin n, u (k i) ^ (x.1 i : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, shojiBasisVec_def,
        map_mul, mul_apply_eq_comp, tMonomial_def, regularRep_polyEvalHom_apply,
        regularRep_Tw_repOmega_of_length_le (hx₀max x hx)]
      simp only [map_prod, map_pow, MvPolynomial.aeval_X, Function.comp_apply]
      dsimp only [w₀]
      by_cases hxw : x.2 = x₀.2
      · simp only [hxw, ↓reduceIte, mul_one]
      · have hwx : x₀.2 ≠ x.2 := Ne.symm hxw
        simp only [hwx, hxw, ↓reduceIte, mul_zero]
    rw [hfilter] at happly
    rw [← happly]
    symm
    refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ _ x₂ hx₂ _ heq
      exact Prod.ext heq ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
    · intro c _ hc
      have hcz : l (c, w₀) ≠ 0 := fun h0 ↦ hc (by simp [h0])
      exact ⟨(c, w₀), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hcz, rfl⟩, hc, rfl⟩
    · intro x hx _
      rw [← (Finset.mem_filter.mp hx).2]
  have hα := eq_zero_of_sum_prod_pow_eq_zero hΔ hvanish
  exact (Finsupp.mem_support_iff.mp hx₀mem) (congrFun hα x₀.1)

/-- Linear independence of Shoji's family $\{t_1^{c_1} \cdots t_n^{c_n} T_w\}$ via `regularRep`. -/
theorem linearIndependent_shojiBasisVec :
    LinearIndependent R (shojiBasisVec (R := R) q u hΔ (n := n)) := by
  rw [linearIndependent_iff]
  intro l hl
  exact eq_zero_of_regularRep_linearCombination_eq_zero (by rw [hl, map_zero])


end ShojiBasis

end Papers.arxiv_2308_10387
