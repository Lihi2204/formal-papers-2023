module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Mikhail Neklyudov,
   Kaiming Zhao, "Stretching maps for tensors", arXiv:2302.03160,
   https://arxiv.org/abs/2302.03160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Truncated Polynomial Grid Model for Two-Variable Differential Chains

This internal helper module provides the truncated two-variable polynomial space
`Fin p × Fin q → ℂ` equipped with the derivation `polyGridDeriv p q` (`\partial_x + \partial_y`),
multiplication by `x - y` (`mulDiffXY p q`), and its left inverse (`unDiffXY p q`), used in
`Papers.«arxiv-2302.03160».JordanForm` to determine the Jordan canonical form of
`\rho_{p,q}(J_p(a) \otimes J_q(b))` for `ab \neq 0`.

## Main declarations

* `polyGridDeriv`: truncated differential operator `\partial_x + \partial_y` on
  `Fin p × Fin q → ℂ`.
* `polyGridDeriv_apply`: pointwise evaluation formula for `polyGridDeriv p q f st`.
* `mulDiffXY`: truncated multiplication by `x - y` on `Fin p × Fin q → ℂ`.
* `unDiffXY`: left inverse to `mulDiffXY p q` on polynomials vanishing on the top boundary.
* `unDiffXY_mulDiffXY`: left-inverse identity `unDiffXY p q (mulDiffXY p q f) = f` under
  top-boundary vanishing.
* `polyGridDeriv_mulDiffXY_of_vanish`: commutation of `polyGridDeriv p q` and `mulDiffXY p q`
  under top-boundary vanishing.
* `evalDiag`: sum of coefficients along the anti-diagonal `s + t = d`.
* `evalDiag_mulDiffXY`: vanishing of `evalDiag (d + 1) (mulDiffXY p q f)` on strictly interior
  anti-diagonal support.
* `evalDiag_polyGridDeriv`: action of `polyGridDeriv p q` on anti-diagonal coefficient sums.
* `jordanBaseTop`: top generator of the `k`-th Jordan chain on the `p × q` grid.
* `jordanChainPoly`: `r`-th element of the `k`-th Jordan chain on `Fin p × Fin q → ℂ`.
* `jordanChainPoly_supp`: anti-diagonal degree and grid-bound support of `jordanChainPoly`.
* `jordanChainPoly_top_zero`: nilpotency of `polyGridDeriv p q` at chain length `p + q - 2 * k - 1`.
* `linearIndependent_jordanChainPoly`: linear independence of the Jordan chain basis elements.
* `sum_min_jordanSizes`: total dimension identity `∑ k, (p + q - 2 * k - 1) = p * q`.
* `finrank_ker_polyGridDeriv_pow`: kernel dimension `Module.finrank ℂ (LinearMap.ker ...)`.
-/

@[expose] public section

namespace Papers.arxiv_2302_03160

section PolyGridModel

/-- Truncated differential operator `\partial_x + \partial_y` on `Fin p × Fin q → ℂ`. -/
def polyGridDeriv (p q : ℕ) : Module.End ℂ (Fin p × Fin q → ℂ) where
  toFun f st :=
    (if h1 : (st.1 : ℕ) + 1 < p then
      (((st.1 : ℕ) + 1 : ℂ)) * f (⟨(st.1 : ℕ) + 1, h1⟩, st.2) else 0) +
    (if h2 : (st.2 : ℕ) + 1 < q then
      (((st.2 : ℕ) + 1 : ℂ)) * f (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) else 0)
  map_add' f g := by ext st; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext st; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Pointwise evaluation formula for `polyGridDeriv p q f st`. -/
@[simp] theorem polyGridDeriv_apply (p q : ℕ) (f : Fin p × Fin q → ℂ) (st : Fin p × Fin q) :
    polyGridDeriv p q f st =
      (if h1 : (st.1 : ℕ) + 1 < p then
        (((st.1 : ℕ) + 1 : ℂ)) * f (⟨(st.1 : ℕ) + 1, h1⟩, st.2) else 0) +
      (if h2 : (st.2 : ℕ) + 1 < q then
        (((st.2 : ℕ) + 1 : ℂ)) * f (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) else 0) := rfl

/-- Truncated multiplication by `x - y` on `Fin p × Fin q → ℂ`. -/
def mulDiffXY (p q : ℕ) : Module.End ℂ (Fin p × Fin q → ℂ) where
  toFun f st :=
    (if h1 : 0 < (st.1 : ℕ) then f (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) else 0) -
    (if h2 : 0 < (st.2 : ℕ) then f (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) else 0)
  map_add' f g := by ext st; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext st; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma mulDiffXY_apply (p q : ℕ) (f : Fin p × Fin q → ℂ) (st : Fin p × Fin q) :
    mulDiffXY p q f st =
      (if h1 : 0 < (st.1 : ℕ) then f (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) else 0) -
      (if h2 : 0 < (st.2 : ℕ) then f (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) else 0) := rfl

/-- Left inverse to `mulDiffXY p q` on polynomials vanishing along the top boundary. -/
def unDiffXY (p q : ℕ) : Module.End ℂ (Fin p × Fin q → ℂ) where
  toFun g st :=
    -∑ j ∈ Finset.range ((st.1 : ℕ) + 1),
      if h : (st.2 : ℕ) + 1 + j < q then
        g (⟨(st.1 : ℕ) - j, by omega⟩, ⟨(st.2 : ℕ) + 1 + j, h⟩)
      else 0
  map_add' f g := by
    ext st; dsimp only [Pi.add_apply]
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  map_smul' c f := by
    ext st; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hneg : c * -∑ j ∈ Finset.range ((st.1 : ℕ) + 1),
        (if h : (st.2 : ℕ) + 1 + j < q then
          f (⟨(st.1 : ℕ) - j, by omega⟩, ⟨(st.2 : ℕ) + 1 + j, h⟩) else 0) =
      -(c * ∑ j ∈ Finset.range ((st.1 : ℕ) + 1),
        (if h : (st.2 : ℕ) + 1 + j < q then
          f (⟨(st.1 : ℕ) - j, by omega⟩, ⟨(st.2 : ℕ) + 1 + j, h⟩) else 0)) := by ring
    rw [hneg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring

/-- `unDiffXY p q` is a left inverse to `mulDiffXY p q` on grid polynomials vanishing on the top
boundary `s = p - 1` or `t = q - 1`. -/
theorem unDiffXY_mulDiffXY {p q : ℕ} (f : Fin p × Fin q → ℂ)
    (hvan : ∀ st : Fin p × Fin q, (st.1 : ℕ) = p - 1 ∨ (st.2 : ℕ) = q - 1 → f st = 0) :
    unDiffXY p q (mulDiffXY p q f) = f := by
  ext ⟨s, t⟩
  dsimp only [unDiffXY, mulDiffXY, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ j ∈ Finset.range ((s : ℕ) + 1),
      (if h : (t : ℕ) + 1 + j < q then
        (if h1 : 0 < (s : ℕ) - j then
          f (⟨(s : ℕ) - j - 1, by omega⟩, ⟨(t : ℕ) + 1 + j, h⟩) else 0) -
        (if h2 : 0 < (t : ℕ) + 1 + j then
          f (⟨(s : ℕ) - j, by omega⟩, ⟨(t : ℕ) + 1 + j - 1, by omega⟩) else 0)
      else 0) =
      (if h1 : 0 < (s : ℕ) - j then
        if h : (t : ℕ) + 1 + j < q then
          f (⟨(s : ℕ) - j - 1, by omega⟩, ⟨(t : ℕ) + 1 + j, h⟩) else 0
      else 0) -
      (if h0 : (t : ℕ) + j < q then
        f (⟨(s : ℕ) - j, by omega⟩, ⟨(t : ℕ) + j, h0⟩)
      else 0) := by
    intro j _
    by_cases h : (t : ℕ) + 1 + j < q
    · have h0 : (t : ℕ) + j < q := by omega
      have h2 : 0 < (t : ℕ) + 1 + j := by omega
      have hfin : (⟨(t : ℕ) + 1 + j - 1, by omega⟩ : Fin q) = ⟨(t : ℕ) + j, h0⟩ := by
        ext; dsimp only; omega
      simp only [h, ↓reduceDIte, h2, h0, hfin]
    · by_cases h0 : (t : ℕ) + j < q
      · have htq : (t : ℕ) + j = q - 1 := by omega
        have h0' := hvan (⟨(s : ℕ) - j, by omega⟩, ⟨(t : ℕ) + j, h0⟩) (Or.inr htq)
        simp only [h, h0, h0', ↓reduceDIte, sub_zero]
        split_ifs <;> ring
      · simp only [h, h0, ↓reduceDIte, sub_zero]
        split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  let a : ℕ → ℂ := fun j ↦
    if h0 : (t : ℕ) + j < q then f (⟨(s : ℕ) - j, by omega⟩, ⟨(t : ℕ) + j, h0⟩) else 0
  have hshift :
      ∑ j ∈ Finset.range ((s : ℕ) + 1),
        (if h1 : 0 < (s : ℕ) - j then
          if h : (t : ℕ) + 1 + j < q then
            f (⟨(s : ℕ) - j - 1, by omega⟩, ⟨(t : ℕ) + 1 + j, h⟩) else 0
        else 0) =
      ∑ j ∈ Finset.range (s : ℕ), a (j + 1) := by
    rw [Finset.sum_range_succ]
    have hlast :
        (if h1 : 0 < (s : ℕ) - (s : ℕ) then
          if h : (t : ℕ) + 1 + (s : ℕ) < q then
            f (⟨(s : ℕ) - (s : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1 + (s : ℕ), h⟩) else 0
        else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < (s : ℕ) := Finset.mem_range.mp hj
    have h1 : 0 < (s : ℕ) - j := by omega
    dsimp only [a]
    by_cases h : (t : ℕ) + 1 + j < q
    · have h0 : (t : ℕ) + (j + 1) < q := by omega
      have hfx : (⟨(s : ℕ) - j - 1, by omega⟩ : Fin p) = ⟨(s : ℕ) - (j + 1), by omega⟩ := by
        ext; dsimp only; omega
      have hfy : (⟨(t : ℕ) + 1 + j, h⟩ : Fin q) = ⟨(t : ℕ) + (j + 1), h0⟩ := by
        ext; dsimp only; omega
      simp only [h1, h, h0, ↓reduceDIte, hfx, hfy]
    · have h0 : ¬((t : ℕ) + (j + 1) < q) := by omega
      simp only [h1, h, h0, ↓reduceDIte]
  rw [hshift, Finset.sum_range_succ' a (s : ℕ)]
  have ha0 : a 0 = f (s, t) := by
    dsimp only [a]
    simp only [Nat.add_zero, t.isLt, ↓reduceDIte, Nat.sub_zero, Fin.eta]
  rw [ha0]
  ring

/-- `polyGridDeriv p q` commutes with `mulDiffXY p q` on grid polynomials vanishing on the top
boundary `s = p - 1` or `t = q - 1`. -/
theorem polyGridDeriv_mulDiffXY_of_vanish {p q : ℕ} (f : Fin p × Fin q → ℂ)
    (hvan : ∀ st : Fin p × Fin q, (st.1 : ℕ) = p - 1 ∨ (st.2 : ℕ) = q - 1 → f st = 0) :
    polyGridDeriv p q (mulDiffXY p q f) = mulDiffXY p q (polyGridDeriv p q f) := by
  ext ⟨s, t⟩
  dsimp only [polyGridDeriv, mulDiffXY, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 :
      (if h1 : (s : ℕ) + 1 < p then
        (((s : ℕ) + 1 : ℂ)) *
          ((if h1' : 0 < (s : ℕ) + 1 then
            f (⟨(s : ℕ) + 1 - 1, by omega⟩, t) else 0) -
          (if h2' : 0 < (t : ℕ) then
            f (⟨(s : ℕ) + 1, h1⟩, ⟨(t : ℕ) - 1, by omega⟩) else 0))
      else 0) =
      (((s : ℕ) + 1 : ℂ)) * f (s, t) -
        (if h1 : (s : ℕ) + 1 < p then
          if h2' : 0 < (t : ℕ) then
            (((s : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) + 1, h1⟩, ⟨(t : ℕ) - 1, by omega⟩)
          else 0
        else 0) := by
    by_cases h1 : (s : ℕ) + 1 < p
    · have hs : (⟨(s : ℕ) + 1 - 1, by omega⟩ : Fin p) = s := by ext; dsimp only; omega
      simp only [h1, ↓reduceDIte, show 0 < (s : ℕ) + 1 by omega, hs]
      split_ifs <;> ring
    · have hsp : (s : ℕ) = p - 1 := by omega
      simp only [h1, ↓reduceDIte, hvan (s, t) (Or.inl hsp), mul_zero, sub_zero]
  have h2 :
      (if h2 : (t : ℕ) + 1 < q then
        (((t : ℕ) + 1 : ℂ)) *
          ((if h1' : 0 < (s : ℕ) then
            f (⟨(s : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1, h2⟩) else 0) -
          (if h2' : 0 < (t : ℕ) + 1 then
            f (s, ⟨(t : ℕ) + 1 - 1, by omega⟩) else 0))
      else 0) =
      (if h2 : (t : ℕ) + 1 < q then
        if h1' : 0 < (s : ℕ) then
          (((t : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1, h2⟩)
        else 0
      else 0) - (((t : ℕ) + 1 : ℂ)) * f (s, t) := by
    by_cases h2 : (t : ℕ) + 1 < q
    · have ht : (⟨(t : ℕ) + 1 - 1, by omega⟩ : Fin q) = t := by ext; dsimp only; omega
      simp only [h2, ↓reduceDIte, show 0 < (t : ℕ) + 1 by omega, ht]
      split_ifs <;> ring
    · have htq : (t : ℕ) = q - 1 := by omega
      simp only [h2, ↓reduceDIte, hvan (s, t) (Or.inr htq), mul_zero, zero_sub, neg_zero]
  have h3 :
      (if h1 : 0 < (s : ℕ) then
        (if h1' : (s : ℕ) - 1 + 1 < p then
          ((((s : ℕ) - 1 : ℕ) : ℂ) + 1) * f (⟨(s : ℕ) - 1 + 1, h1'⟩, t) else 0) +
        (if h2' : (t : ℕ) + 1 < q then
          (((t : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1, h2'⟩) else 0)
      else 0) =
      ((s : ℕ) : ℂ) * f (s, t) +
        (if h2' : (t : ℕ) + 1 < q then
          if h1 : 0 < (s : ℕ) then
            (((t : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) - 1, by omega⟩, ⟨(t : ℕ) + 1, h2'⟩)
          else 0
        else 0) := by
    by_cases h1 : 0 < (s : ℕ)
    · have hs : (⟨(s : ℕ) - 1 + 1, by omega⟩ : Fin p) = s := by ext; dsimp only; omega
      have hsc : (((s : ℕ) - 1 : ℕ) : ℂ) + 1 = ((s : ℕ) : ℂ) := by
        exact_mod_cast (show (s : ℕ) - 1 + 1 = (s : ℕ) by omega)
      simp only [h1, ↓reduceDIte, show (s : ℕ) - 1 + 1 < p by omega, hs, hsc]
    · have hs0 : (s : ℕ) = 0 := by omega
      simp [hs0]
  have h4 :
      (if h2 : 0 < (t : ℕ) then
        (if h1' : (s : ℕ) + 1 < p then
          (((s : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) + 1, h1'⟩, ⟨(t : ℕ) - 1, by omega⟩) else 0) +
        (if h2' : (t : ℕ) - 1 + 1 < q then
          ((((t : ℕ) - 1 : ℕ) : ℂ) + 1) * f (s, ⟨(t : ℕ) - 1 + 1, h2'⟩) else 0)
      else 0) =
      (if h1' : (s : ℕ) + 1 < p then
        if h2 : 0 < (t : ℕ) then
          (((s : ℕ) + 1 : ℂ)) * f (⟨(s : ℕ) + 1, h1'⟩, ⟨(t : ℕ) - 1, by omega⟩)
        else 0
      else 0) + ((t : ℕ) : ℂ) * f (s, t) := by
    by_cases h2 : 0 < (t : ℕ)
    · have ht : (⟨(t : ℕ) - 1 + 1, by omega⟩ : Fin q) = t := by ext; dsimp only; omega
      have htc : (((t : ℕ) - 1 : ℕ) : ℂ) + 1 = ((t : ℕ) : ℂ) := by
        exact_mod_cast (show (t : ℕ) - 1 + 1 = (t : ℕ) by omega)
      simp only [h2, ↓reduceDIte, show (t : ℕ) - 1 + 1 < q by omega, ht, htc]
    · have ht0 : (t : ℕ) = 0 := by omega
      simp [ht0]
  rw [h1, h2, h3, h4]
  ring

/-- Sum of coefficients along the anti-diagonal `s + t = d`. -/
def evalDiag {p q : ℕ} (d : ℕ) : (Fin p × Fin q → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ st : Fin p × Fin q, if (st.1 : ℕ) + (st.2 : ℕ) = d then f st else 0
  map_add' f g := by simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
  map_smul' c f := by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    split_ifs <;> ring

/-- Multiplying a polynomial supported on the strictly interior anti-diagonal `s + t = d`
(`s < p - 1`, `t < q - 1`) by `x - y` yields zero anti-diagonal sum in degree `d + 1`. -/
theorem evalDiag_mulDiffXY {p q d : ℕ} (f : Fin p × Fin q → ℂ)
    (hsupp : ∀ st : Fin p × Fin q, f st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = d ∧ (st.1 : ℕ) < p - 1 ∧ (st.2 : ℕ) < q - 1) :
    evalDiag (d + 1) (mulDiffXY p q f) = 0 := by
  dsimp only [evalDiag, mulDiffXY, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = d + 1 then
          if h1 : 0 < (st.1 : ℕ) then f (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) else 0
        else 0) =
      ∑ st : Fin p × Fin q, if (st.1 : ℕ) + (st.2 : ℕ) = d then f st else 0 := by
    refine Finset.sum_bij_ne_zero
      (fun st _ _ ↦ (⟨(st.1 : ℕ) - 1, by omega⟩, st.2)) ?_ ?_ ?_ ?_
    · intro st _ _; exact Finset.mem_univ _
    · intro st₁ _ hne₁ st₂ _ hne₂ heq
      by_cases hd₁ : (st₁.1 : ℕ) + (st₁.2 : ℕ) = d + 1; swap; · simp [hd₁] at hne₁
      by_cases hs₁ : 0 < (st₁.1 : ℕ); swap; · simp [hd₁, hs₁] at hne₁
      by_cases hd₂ : (st₂.1 : ℕ) + (st₂.2 : ℕ) = d + 1; swap; · simp [hd₂] at hne₂
      by_cases hs₂ : 0 < (st₂.1 : ℕ); swap; · simp [hd₂, hs₂] at hne₂
      obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have h0 := congrArg Fin.val heq1
      dsimp only at h0
      ext
      · omega
      · exact congrArg Fin.val heq2
    · intro ab _ hne
      by_cases hd : (ab.1 : ℕ) + (ab.2 : ℕ) = d; swap; · simp [hd] at hne
      simp only [hd, ↓reduceIte] at hne
      obtain ⟨_, hsp, _⟩ := hsupp ab hne
      refine ⟨(⟨(ab.1 : ℕ) + 1, by omega⟩, ab.2), Finset.mem_univ _, ?_, ?_⟩
      · have hd' : (ab.1 : ℕ) + 1 + (ab.2 : ℕ) = d + 1 := by omega
        have hp' : 0 < (ab.1 : ℕ) + 1 := by omega
        simp [hd', hp', hne]
      · ext <;> simp
    · intro st _ hne
      by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = d + 1; swap; · simp [hd] at hne
      by_cases hs : 0 < (st.1 : ℕ); swap; · simp [hd, hs] at hne
      have hd' : (st.1 : ℕ) - 1 + (st.2 : ℕ) = d := by omega
      simp [hd, hs, hd']
  have h2 :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = d + 1 then
          if h2 : 0 < (st.2 : ℕ) then f (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) else 0
        else 0) =
      ∑ st : Fin p × Fin q, if (st.1 : ℕ) + (st.2 : ℕ) = d then f st else 0 := by
    refine Finset.sum_bij_ne_zero
      (fun st _ _ ↦ (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro st _ _; exact Finset.mem_univ _
    · intro st₁ _ hne₁ st₂ _ hne₂ heq
      by_cases hd₁ : (st₁.1 : ℕ) + (st₁.2 : ℕ) = d + 1; swap; · simp [hd₁] at hne₁
      by_cases ht₁ : 0 < (st₁.2 : ℕ); swap; · simp [hd₁, ht₁] at hne₁
      by_cases hd₂ : (st₂.1 : ℕ) + (st₂.2 : ℕ) = d + 1; swap; · simp [hd₂] at hne₂
      by_cases ht₂ : 0 < (st₂.2 : ℕ); swap; · simp [hd₂, ht₂] at hne₂
      obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have h0 := congrArg Fin.val heq2
      dsimp only at h0
      ext
      · exact congrArg Fin.val heq1
      · omega
    · intro ab _ hne
      by_cases hd : (ab.1 : ℕ) + (ab.2 : ℕ) = d; swap; · simp [hd] at hne
      simp only [hd, ↓reduceIte] at hne
      obtain ⟨_, _, htq⟩ := hsupp ab hne
      refine ⟨(ab.1, ⟨(ab.2 : ℕ) + 1, by omega⟩), Finset.mem_univ _, ?_, ?_⟩
      · have hd' : (ab.1 : ℕ) + ((ab.2 : ℕ) + 1) = d + 1 := by omega
        have hq' : 0 < (ab.2 : ℕ) + 1 := by omega
        simp [hd', hq', hne]
      · ext <;> simp
    · intro st _ hne
      by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = d + 1; swap; · simp [hd] at hne
      by_cases ht : 0 < (st.2 : ℕ); swap; · simp [hd, ht] at hne
      have hd' : (st.1 : ℕ) + ((st.2 : ℕ) - 1) = d := by omega
      simp [hd, ht, hd']
  have hsplit :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = d + 1 then
          (if h1 : 0 < (st.1 : ℕ) then f (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) else 0) -
          (if h2 : 0 < (st.2 : ℕ) then f (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) else 0)
        else 0) =
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = d + 1 then
          if h1 : 0 < (st.1 : ℕ) then f (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) else 0
        else 0) -
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = d + 1 then
          if h2 : 0 < (st.2 : ℕ) then f (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) else 0
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, h1, h2, sub_self]

/-- Applying `polyGridDeriv p q` scales the anti-diagonal sum in degree `e + 1` by `e + 1`. -/
theorem evalDiag_polyGridDeriv {p q e : ℕ} (g : Fin p × Fin q → ℂ) :
    evalDiag e (polyGridDeriv p q g) = ((e + 1 : ℂ)) * evalDiag (e + 1) g := by
  dsimp only [evalDiag, polyGridDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e then
          if h1 : (st.1 : ℕ) + 1 < p then
            (((st.1 : ℕ) + 1 : ℂ)) * g (⟨(st.1 : ℕ) + 1, h1⟩, st.2)
          else 0
        else 0) =
      ∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e + 1 then ((st.1 : ℕ) : ℂ) * g st else 0 := by
    refine Finset.sum_bij_ne_zero
      (fun st _ hne ↦ (⟨(st.1 : ℕ) + 1, by
        by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = e; swap; · simp [hd] at hne
        by_cases h1 : (st.1 : ℕ) + 1 < p; swap; · simp [hd, h1] at hne
        exact h1⟩, st.2)) ?_ ?_ ?_ ?_
    · intro st _ _; exact Finset.mem_univ _
    · intro st₁ _ hne₁ st₂ _ hne₂ heq
      by_cases hd₁ : (st₁.1 : ℕ) + (st₁.2 : ℕ) = e; swap; · simp [hd₁] at hne₁
      by_cases h1₁ : (st₁.1 : ℕ) + 1 < p; swap; · simp [hd₁, h1₁] at hne₁
      by_cases hd₂ : (st₂.1 : ℕ) + (st₂.2 : ℕ) = e; swap; · simp [hd₂] at hne₂
      by_cases h1₂ : (st₂.1 : ℕ) + 1 < p; swap; · simp [hd₂, h1₂] at hne₂
      obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have h0 := congrArg Fin.val heq1
      dsimp only at h0
      ext
      · omega
      · exact congrArg Fin.val heq2
    · intro ab _ hne
      by_cases hd : (ab.1 : ℕ) + (ab.2 : ℕ) = e + 1; swap; · simp [hd] at hne
      simp only [hd, ↓reduceIte] at hne
      have hpos : 0 < (ab.1 : ℕ) := by
        by_contra h0; simp [show (ab.1 : ℕ) = 0 by omega] at hne
      refine ⟨(⟨(ab.1 : ℕ) - 1, by omega⟩, ab.2), Finset.mem_univ _, ?_, ?_⟩
      · have hd' : (ab.1 : ℕ) - 1 + (ab.2 : ℕ) = e := by omega
        have hlt : (ab.1 : ℕ) - 1 + 1 < p := by omega
        have hab : (⟨(ab.1 : ℕ) - 1 + 1, hlt⟩ : Fin p) = ab.1 := by ext; dsimp only; omega
        have hc : (((ab.1 : ℕ) - 1 : ℕ) : ℂ) + 1 = ((ab.1 : ℕ) : ℂ) := by
          exact_mod_cast (show (ab.1 : ℕ) - 1 + 1 = (ab.1 : ℕ) by omega)
        simp only [hd', hlt, ↓reduceIte, ↓reduceDIte, hab, hc]
        exact hne
      · ext <;> simp; omega
    · intro st _ hne
      by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = e; swap; · simp [hd] at hne
      by_cases h1 : (st.1 : ℕ) + 1 < p; swap; · simp [hd, h1] at hne
      have hd' : (st.1 : ℕ) + 1 + (st.2 : ℕ) = e + 1 := by omega
      simp [hd, h1, hd']
  have h2 :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e then
          if h2 : (st.2 : ℕ) + 1 < q then
            (((st.2 : ℕ) + 1 : ℂ)) * g (st.1, ⟨(st.2 : ℕ) + 1, h2⟩)
          else 0
        else 0) =
      ∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e + 1 then ((st.2 : ℕ) : ℂ) * g st else 0 := by
    refine Finset.sum_bij_ne_zero
      (fun st _ hne ↦ (st.1, ⟨(st.2 : ℕ) + 1, by
        by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = e; swap; · simp [hd] at hne
        by_cases h2 : (st.2 : ℕ) + 1 < q; swap; · simp [hd, h2] at hne
        exact h2⟩)) ?_ ?_ ?_ ?_
    · intro st _ _; exact Finset.mem_univ _
    · intro st₁ _ hne₁ st₂ _ hne₂ heq
      by_cases hd₁ : (st₁.1 : ℕ) + (st₁.2 : ℕ) = e; swap; · simp [hd₁] at hne₁
      by_cases h2₁ : (st₁.2 : ℕ) + 1 < q; swap; · simp [hd₁, h2₁] at hne₁
      by_cases hd₂ : (st₂.1 : ℕ) + (st₂.2 : ℕ) = e; swap; · simp [hd₂] at hne₂
      by_cases h2₂ : (st₂.2 : ℕ) + 1 < q; swap; · simp [hd₂, h2₂] at hne₂
      obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have h0 := congrArg Fin.val heq2
      dsimp only at h0
      ext
      · exact congrArg Fin.val heq1
      · omega
    · intro ab _ hne
      by_cases hd : (ab.1 : ℕ) + (ab.2 : ℕ) = e + 1; swap; · simp [hd] at hne
      simp only [hd, ↓reduceIte] at hne
      have hpos : 0 < (ab.2 : ℕ) := by
        by_contra h0; simp [show (ab.2 : ℕ) = 0 by omega] at hne
      refine ⟨(ab.1, ⟨(ab.2 : ℕ) - 1, by omega⟩), Finset.mem_univ _, ?_, ?_⟩
      · have hd' : (ab.1 : ℕ) + ((ab.2 : ℕ) - 1) = e := by omega
        have hlt : (ab.2 : ℕ) - 1 + 1 < q := by omega
        have hab : (⟨(ab.2 : ℕ) - 1 + 1, hlt⟩ : Fin q) = ab.2 := by ext; dsimp only; omega
        have hc : (((ab.2 : ℕ) - 1 : ℕ) : ℂ) + 1 = ((ab.2 : ℕ) : ℂ) := by
          exact_mod_cast (show (ab.2 : ℕ) - 1 + 1 = (ab.2 : ℕ) by omega)
        simp only [hd', hlt, ↓reduceIte, ↓reduceDIte, hab, hc]
        exact hne
      · ext <;> simp; omega
    · intro st _ hne
      by_cases hd : (st.1 : ℕ) + (st.2 : ℕ) = e; swap; · simp [hd] at hne
      by_cases h2 : (st.2 : ℕ) + 1 < q; swap; · simp [hd, h2] at hne
      have hd' : (st.1 : ℕ) + ((st.2 : ℕ) + 1) = e + 1 := by omega
      simp [hd, h2, hd']
  have hsplit :
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e then
          (if h1 : (st.1 : ℕ) + 1 < p then
            (((st.1 : ℕ) + 1 : ℂ)) * g (⟨(st.1 : ℕ) + 1, h1⟩, st.2) else 0) +
          (if h2 : (st.2 : ℕ) + 1 < q then
            (((st.2 : ℕ) + 1 : ℂ)) * g (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) else 0)
        else 0) =
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e then
          if h1 : (st.1 : ℕ) + 1 < p then
            (((st.1 : ℕ) + 1 : ℂ)) * g (⟨(st.1 : ℕ) + 1, h1⟩, st.2) else 0
        else 0) +
      (∑ st : Fin p × Fin q,
        if (st.1 : ℕ) + (st.2 : ℕ) = e then
          if h2 : (st.2 : ℕ) + 1 < q then
            (((st.2 : ℕ) + 1 : ℂ)) * g (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) else 0
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun st _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  split_ifs with hd
  · have hsc : (((st.1 : ℕ) : ℂ) + ((st.2 : ℕ) : ℂ)) = ((e + 1 : ℂ)) := by
      exact_mod_cast hd
    linear_combination g st * hsc
  · ring

/-- Top generator of the `k`-th Jordan chain on the `p × q` polynomial grid. -/
noncomputable def jordanBaseTop (p q k : ℕ) : Fin p × Fin q → ℂ :=
  fun st ↦
    if (st.1 : ℕ) = p - k - 1 ∧ (st.2 : ℕ) = q - k - 1 then
      ((Nat.factorial (p - k - 1) : ℂ)⁻¹) * ((Nat.factorial (q - k - 1) : ℂ)⁻¹)
    else 0

private theorem polyGridDeriv_pow_supp {p q r d : ℕ} (f : Fin p × Fin q → ℂ)
    (hsupp : ∀ st : Fin p × Fin q, f st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = d + r ∧ (st.1 : ℕ) ≤ p - 1 ∧ (st.2 : ℕ) ≤ q - 1) :
    ∀ st : Fin p × Fin q, ((polyGridDeriv p q ^ r) f) st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = d ∧ (st.1 : ℕ) ≤ p - 1 ∧ (st.2 : ℕ) ≤ q - 1 := by
  induction r generalizing d with
  | zero =>
    intro st hne; simpa using hsupp st hne
  | succ r ih =>
    intro st hne
    rw [pow_succ', mul_apply_eq_comp, polyGridDeriv_apply] at hne
    by_cases h1 : (st.1 : ℕ) + 1 < p
    · by_cases h2 : (st.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte] at hne
        by_cases ha : ((polyGridDeriv p q ^ r) f) (⟨(st.1 : ℕ) + 1, h1⟩, st.2) = 0
        · rw [ha, mul_zero, zero_add] at hne
          have hb : ((polyGridDeriv p q ^ r) f) (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) ≠ 0 :=
            fun h ↦ hne (by simp [h])
          obtain ⟨hdeg, hp', hq'⟩ := ih (d := d + 1)
            (fun x hx ↦ by obtain ⟨h0, h1', h2'⟩ := hsupp x hx; exact ⟨by omega, h1', h2'⟩)
            (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) hb
          dsimp only at hdeg hp' hq'
          exact ⟨by omega, hp', by omega⟩
        · obtain ⟨hdeg, hp', hq'⟩ := ih (d := d + 1)
            (fun x hx ↦ by obtain ⟨h0, h1', h2'⟩ := hsupp x hx; exact ⟨by omega, h1', h2'⟩)
            (⟨(st.1 : ℕ) + 1, h1⟩, st.2) ha
          dsimp only at hdeg hp' hq'
          exact ⟨by omega, by omega, hq'⟩
      · simp only [h1, h2, ↓reduceDIte, add_zero] at hne
        have ha : ((polyGridDeriv p q ^ r) f) (⟨(st.1 : ℕ) + 1, h1⟩, st.2) ≠ 0 :=
          fun h ↦ hne (by simp [h])
        obtain ⟨hdeg, hp', hq'⟩ := ih (d := d + 1)
          (fun x hx ↦ by obtain ⟨h0, h1', h2'⟩ := hsupp x hx; exact ⟨by omega, h1', h2'⟩)
          (⟨(st.1 : ℕ) + 1, h1⟩, st.2) ha
        dsimp only at hdeg hp' hq'
        exact ⟨by omega, by omega, hq'⟩
    · by_cases h2 : (st.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte, zero_add] at hne
        have hb : ((polyGridDeriv p q ^ r) f) (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) ≠ 0 :=
          fun h ↦ hne (by simp [h])
        obtain ⟨hdeg, hp', hq'⟩ := ih (d := d + 1)
          (fun x hx ↦ by obtain ⟨h0, h1', h2'⟩ := hsupp x hx; exact ⟨by omega, h1', h2'⟩)
          (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) hb
        dsimp only at hdeg hp' hq'
        exact ⟨by omega, hp', by omega⟩
      · simp [h1, h2] at hne

private theorem mulDiffXY_pow_supp {p q j d sMax tMax : ℕ} (f : Fin p × Fin q → ℂ)
    (hsMax : sMax + j ≤ p - 1) (htMax : tMax + j ≤ q - 1)
    (hsupp : ∀ st : Fin p × Fin q, f st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = d ∧ (st.1 : ℕ) ≤ sMax ∧ (st.2 : ℕ) ≤ tMax) :
    ∀ st : Fin p × Fin q, ((mulDiffXY p q ^ j) f) st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = d + j ∧
        (st.1 : ℕ) ≤ sMax + j ∧ (st.2 : ℕ) ≤ tMax + j := by
  induction j with
  | zero =>
    intro st hne; simpa using hsupp st hne
  | succ j ih =>
    intro st hne
    rw [pow_succ', mul_apply_eq_comp, mulDiffXY_apply] at hne
    by_cases h1 : 0 < (st.1 : ℕ)
    · by_cases h2 : 0 < (st.2 : ℕ)
      · simp only [h1, h2, ↓reduceDIte] at hne
        by_cases ha : ((mulDiffXY p q ^ j) f) (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) = 0
        · rw [ha, zero_sub, neg_ne_zero] at hne
          obtain ⟨hdeg, hp', hq'⟩ := ih (by omega) (by omega)
            (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) hne
          dsimp only at hdeg hp' hq'
          exact ⟨by omega, by omega, by omega⟩
        · obtain ⟨hdeg, hp', hq'⟩ := ih (by omega) (by omega)
            (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) ha
          dsimp only at hdeg hp' hq'
          exact ⟨by omega, by omega, by omega⟩
      · simp only [h1, h2, ↓reduceDIte, sub_zero] at hne
        obtain ⟨hdeg, hp', hq'⟩ := ih (by omega) (by omega)
          (⟨(st.1 : ℕ) - 1, by omega⟩, st.2) hne
        dsimp only at hdeg hp' hq'
        exact ⟨by omega, by omega, by omega⟩
    · by_cases h2 : 0 < (st.2 : ℕ)
      · simp only [h1, h2, ↓reduceDIte, zero_sub, neg_ne_zero] at hne
        obtain ⟨hdeg, hp', hq'⟩ := ih (by omega) (by omega)
          (st.1, ⟨(st.2 : ℕ) - 1, by omega⟩) hne
        dsimp only at hdeg hp' hq'
        exact ⟨by omega, by omega, by omega⟩
      · simp [h1, h2] at hne

private theorem polyGridDeriv_comm_mulDiffXY_pow {p q j : ℕ} (f : Fin p × Fin q → ℂ)
    (hsMax : ∀ st : Fin p × Fin q, f st ≠ 0 →
      (st.1 : ℕ) + j ≤ p - 1 ∧ (st.2 : ℕ) + j ≤ q - 1) :
    polyGridDeriv p q ((mulDiffXY p q ^ j) f) = (mulDiffXY p q ^ j) (polyGridDeriv p q f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    rw [polyGridDeriv_mulDiffXY_of_vanish]
    · congr 1
      exact ih fun st hst ↦ ⟨by have := (hsMax st hst).1; omega,
        by have := (hsMax st hst).2; omega⟩
    · intro st hne
      by_contra h0
      have hbound : ∀ (m : ℕ) (ab : Fin p × Fin q),
          ((mulDiffXY p q ^ m) f) ab ≠ 0 → m ≤ j + 1 →
            (ab.1 : ℕ) + (j + 1 - m) ≤ p - 1 ∧ (ab.2 : ℕ) + (j + 1 - m) ≤ q - 1 := by
        intro m
        induction m with
        | zero => intro ab hab _; simpa using hsMax ab hab
        | succ m ihm =>
          intro ab hab hm
          rw [pow_succ', mul_apply_eq_comp, mulDiffXY_apply] at hab
          by_cases ha : 0 < (ab.1 : ℕ)
          · by_cases hb : 0 < (ab.2 : ℕ)
            · simp only [ha, hb, ↓reduceDIte] at hab
              by_cases hL : ((mulDiffXY p q ^ m) f) (⟨(ab.1 : ℕ) - 1, by omega⟩, ab.2) = 0
              · rw [hL, zero_sub, neg_ne_zero] at hab
                have hb' := ihm _ hab (by omega)
                dsimp only at hb'; omega
              · have ha' := ihm _ hL (by omega)
                dsimp only at ha'; omega
            · simp only [ha, hb, ↓reduceDIte, sub_zero] at hab
              have ha' := ihm _ hab (by omega)
              dsimp only at ha'; omega
          · by_cases hb : 0 < (ab.2 : ℕ)
            · simp only [ha, hb, ↓reduceDIte, zero_sub, neg_ne_zero] at hab
              have hb' := ihm _ hab (by omega)
              dsimp only at hb'; omega
            · simp [ha, hb] at hab
      have hb' := hbound j st h0 (by omega)
      omega

private theorem polyGridDeriv_pow_jordanBaseTop_bound {p q k t : ℕ}
    (ab : Fin p × Fin q)
    (hab : ((polyGridDeriv p q ^ t) (jordanBaseTop p q k)) ab ≠ 0) :
    (ab.1 : ℕ) ≤ p - k - 1 ∧ (ab.2 : ℕ) ≤ q - k - 1 := by
  induction t generalizing ab with
  | zero =>
    change (jordanBaseTop p q k) ab ≠ 0 at hab
    dsimp only [jordanBaseTop] at hab
    by_cases h : (ab.1 : ℕ) = p - k - 1 ∧ (ab.2 : ℕ) = q - k - 1; swap; · simp [h] at hab
    exact ⟨by omega, by omega⟩
  | succ t iht =>
    rw [pow_succ', mul_apply_eq_comp, polyGridDeriv_apply] at hab
    by_cases h1 : (ab.1 : ℕ) + 1 < p
    · by_cases h2 : (ab.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte] at hab
        by_cases ha : ((polyGridDeriv p q ^ t) (jordanBaseTop p q k))
              (⟨(ab.1 : ℕ) + 1, h1⟩, ab.2) = 0
        · rw [ha, mul_zero, zero_add] at hab
          have hb0 : ((polyGridDeriv p q ^ t) (jordanBaseTop p q k))
              (ab.1, ⟨(ab.2 : ℕ) + 1, h2⟩) ≠ 0 := fun h ↦ hab (by simp [h])
          have hres := iht _ hb0; dsimp only at hres; omega
        · have hres := iht _ ha; dsimp only at hres; omega
      · simp only [h1, h2, ↓reduceDIte, add_zero] at hab
        have ha0 : ((polyGridDeriv p q ^ t) (jordanBaseTop p q k))
            (⟨(ab.1 : ℕ) + 1, h1⟩, ab.2) ≠ 0 := fun h ↦ hab (by simp [h])
        have hres := iht _ ha0; dsimp only at hres; omega
    · by_cases h2 : (ab.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte, zero_add] at hab
        have hb0 : ((polyGridDeriv p q ^ t) (jordanBaseTop p q k))
            (ab.1, ⟨(ab.2 : ℕ) + 1, h2⟩) ≠ 0 := fun h ↦ hab (by simp [h])
        have hres := iht _ hb0; dsimp only at hres; omega
      · simp [h1, h2] at hab

/-- The `r`-th element of the `k`-th Jordan chain `(polyGridDeriv^r)((x - y)^k · jordanBaseTop)`. -/
noncomputable def jordanChainPoly (p q k r : ℕ) : Fin p × Fin q → ℂ :=
  ((polyGridDeriv p q) ^ r) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))

/-- Support of `jordanChainPoly p q k r` lies on the anti-diagonal `s + t = p + q - 2 - k - r`
within the grid bounds `s ≤ p - 1` and `t ≤ q - 1`. -/
theorem jordanChainPoly_supp {p q k r : ℕ} (hk : k < min p q)
    (hr : r < p + q - 2 * k - 1) :
    ∀ st : Fin p × Fin q, jordanChainPoly p q k r st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = p + q - 2 - k - r ∧
        (st.1 : ℕ) ≤ p - 1 ∧ (st.2 : ℕ) ≤ q - 1 := by
  have hkp : k < p := (lt_min_iff.mp hk).1
  have hkq : k < q := (lt_min_iff.mp hk).2
  have hbase : ∀ st : Fin p × Fin q, jordanBaseTop p q k st ≠ 0 →
      (st.1 : ℕ) + (st.2 : ℕ) = (p + q - 2 - 2 * k - r) + r ∧
        (st.1 : ℕ) ≤ p - k - 1 ∧ (st.2 : ℕ) ≤ q - k - 1 := by
    intro st hne
    dsimp only [jordanBaseTop] at hne
    by_cases h : (st.1 : ℕ) = p - k - 1 ∧ (st.2 : ℕ) = q - k - 1; swap; · simp [h] at hne
    exact ⟨by omega, by omega, by omega⟩
  have hmul := mulDiffXY_pow_supp (jordanBaseTop p q k) (j := k)
    (d := (p + q - 2 - 2 * k - r) + r)
    (sMax := p - k - 1) (tMax := q - k - 1) (by omega) (by omega) hbase
  exact polyGridDeriv_pow_supp (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))
    (r := r) (d := p + q - 2 - k - r)
    (fun st hne ↦ by obtain ⟨h0, h1, h2⟩ := hmul st hne; exact ⟨by omega, by omega, by omega⟩)

/-- The `(p + q - 2 * k - 1)`-th iterate of `polyGridDeriv p q` annihilates the `k`-th chain
generator `jordanChainPoly p q k 0`. -/
theorem jordanChainPoly_top_zero {p q k : ℕ} (hk : k < min p q) :
    ((polyGridDeriv p q) ^ (p + q - 2 * k - 1)) (jordanChainPoly p q k 0) = 0 := by
  dsimp only [jordanChainPoly]
  rw [pow_zero]
  change ((polyGridDeriv p q) ^ (p + q - 2 * k - 1))
    (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)) = 0
  have hcomm :
      ((polyGridDeriv p q) ^ (p + q - 2 * k - 1))
        (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)) =
      ((mulDiffXY p q) ^ k)
        (((polyGridDeriv p q) ^ (p + q - 2 * k - 1)) (jordanBaseTop p q k)) := by
    induction (p + q - 2 * k - 1) with
    | zero => simp
    | succ m ih =>
      calc ((polyGridDeriv p q) ^ (m + 1)) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))
          = (polyGridDeriv p q)
              (((polyGridDeriv p q) ^ m) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))) := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = (polyGridDeriv p q)
              (((mulDiffXY p q) ^ k) (((polyGridDeriv p q) ^ m) (jordanBaseTop p q k))) := by
            rw [ih]
        _ = ((mulDiffXY p q) ^ k)
              ((polyGridDeriv p q) (((polyGridDeriv p q) ^ m) (jordanBaseTop p q k))) := by
            refine polyGridDeriv_comm_mulDiffXY_pow _ fun st hst ↦ ?_
            have hres := polyGridDeriv_pow_jordanBaseTop_bound st hst
            omega
        _ = ((mulDiffXY p q) ^ k) (((polyGridDeriv p q) ^ (m + 1)) (jordanBaseTop p q k)) := by
            rw [pow_succ', mul_apply_eq_comp]
  rw [hcomm]
  have hzero : ((polyGridDeriv p q) ^ (p + q - 2 * k - 1)) (jordanBaseTop p q k) = 0 := by
    have hkp : k < p := (lt_min_iff.mp hk).1
    have hkq : k < q := (lt_min_iff.mp hk).2
    ext st
    by_contra hne
    have hsupp := polyGridDeriv_pow_supp (jordanBaseTop p q k)
      (r := p + q - 2 * k - 2) (d := 0)
      (fun ab hab ↦ by
        dsimp only [jordanBaseTop] at hab
        by_cases h : (ab.1 : ℕ) = p - k - 1 ∧ (ab.2 : ℕ) = q - k - 1; swap; · simp [h] at hab
        exact ⟨by omega, by omega, by omega⟩)
    have hidx : p + q - 2 * k - 1 = (p + q - 2 * k - 2) + 1 := by omega
    rw [hidx, pow_succ', mul_apply_eq_comp, polyGridDeriv_apply] at hne
    by_cases h1 : (st.1 : ℕ) + 1 < p
    · by_cases h2 : (st.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte] at hne
        by_cases ha : ((polyGridDeriv p q ^ (p + q - 2 * k - 2)) (jordanBaseTop p q k))
              (⟨(st.1 : ℕ) + 1, h1⟩, st.2) = 0
        · rw [ha, mul_zero, zero_add] at hne
          have hb0 : ((polyGridDeriv p q ^ (p + q - 2 * k - 2)) (jordanBaseTop p q k))
              (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) ≠ 0 := fun h ↦ hne (by simp [h])
          have hres := hsupp _ hb0; dsimp only at hres; omega
        · have hres := hsupp _ ha; dsimp only at hres; omega
      · simp only [h1, h2, ↓reduceDIte, add_zero] at hne
        have ha0 : ((polyGridDeriv p q ^ (p + q - 2 * k - 2)) (jordanBaseTop p q k))
            (⟨(st.1 : ℕ) + 1, h1⟩, st.2) ≠ 0 := fun h ↦ hne (by simp [h])
        have hres := hsupp _ ha0; dsimp only at hres; omega
    · by_cases h2 : (st.2 : ℕ) + 1 < q
      · simp only [h1, h2, ↓reduceDIte, zero_add] at hne
        have hb0 : ((polyGridDeriv p q ^ (p + q - 2 * k - 2)) (jordanBaseTop p q k))
            (st.1, ⟨(st.2 : ℕ) + 1, h2⟩) ≠ 0 := fun h ↦ hne (by simp [h])
        have hres := hsupp _ hb0; dsimp only at hres; omega
      · simp [h1, h2] at hne
  rw [hzero, map_zero]

/-- The Jordan chain elements `jordanChainPoly p q k r` (`k < min p q`,
`r < p + q - 2 * k - 1`) are linearly independent over `ℂ`. -/
theorem linearIndependent_jordanChainPoly (p q : ℕ) :
    LinearIndependent ℂ
      (fun kr : Σ k : Fin (min p q), Fin (p + q - 2 * (k : ℕ) - 1) ↦
        jordanChainPoly p q kr.1.1 kr.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hnot
  push Not at hnot
  let S : Finset (Σ k : Fin (min p q), Fin (p + q - 2 * (k : ℕ) - 1)) :=
    Finset.univ.filter fun kr ↦ c kr ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨kr, hkr⟩ := hnot
    exact ⟨kr, Finset.mem_filter.mpr ⟨Finset.mem_univ kr, hkr⟩⟩
  obtain ⟨kr₀, hkr₀, hmaxDeg⟩ := Finset.exists_max_image S
    (fun kr ↦ p + q - 2 - (kr.1 : ℕ) - (kr.2 : ℕ)) hS
  let d₀ : ℕ := p + q - 2 - (kr₀.1 : ℕ) - (kr₀.2 : ℕ)
  have hk₀p : (kr₀.1 : ℕ) < p := (lt_min_iff.mp kr₀.1.2).1
  have hk₀q : (kr₀.1 : ℕ) < q := (lt_min_iff.mp kr₀.1.2).2
  have hr₀lt : (kr₀.2 : ℕ) < p + q - 2 * (kr₀.1 : ℕ) - 1 := kr₀.2.2
  let Sd : Finset (Σ k : Fin (min p q), Fin (p + q - 2 * (k : ℕ) - 1)) :=
    S.filter fun kr ↦ p + q - 2 - (kr.1 : ℕ) - (kr.2 : ℕ) = d₀
  have hSd : Sd.Nonempty :=
    ⟨kr₀, Finset.mem_filter.mpr ⟨hkr₀, rfl⟩⟩
  obtain ⟨kr₁, hkr₁, hminK⟩ := Finset.exists_min_image Sd (fun kr ↦ (kr.1 : ℕ)) hSd
  let k₁ : ℕ := (kr₁.1 : ℕ)
  let r₁ : ℕ := (kr₁.2 : ℕ)
  have hk₁p : k₁ < p := (lt_min_iff.mp kr₁.1.2).1
  have hk₁q : k₁ < q := (lt_min_iff.mp kr₁.1.2).2
  have hr₁lt : r₁ < p + q - 2 * k₁ - 1 := kr₁.2.2
  have hkr₁S : kr₁ ∈ S := (Finset.mem_filter.mp hkr₁).1
  have hkr₁Deg : p + q - 2 - k₁ - r₁ = d₀ := (Finset.mem_filter.mp hkr₁).2
  have hdeg_sum :
      ∑ kr ∈ Sd, c kr • jordanChainPoly p q kr.1.1 kr.2.1 = 0 := by
    ext st
    rw [Finset.sum_apply, Pi.zero_apply]
    by_cases hst : (st.1 : ℕ) + (st.2 : ℕ) = d₀
    · have hev := congrFun hsum st
      rw [Finset.sum_apply, Pi.zero_apply] at hev
      rw [← hev]
      have hsub_eq :
          (∑ kr ∈ Sd, c kr • jordanChainPoly p q kr.1.1 kr.2.1 st) =
            ∑ kr ∈ Finset.univ, c kr • jordanChainPoly p q kr.1.1 kr.2.1 st := by
        refine Finset.sum_subset (Finset.subset_univ Sd) fun kr _ hnotSd ↦ ?_
        by_cases hckr : c kr = 0
        · simp only [hckr, zero_smul]
        · have hkrS : kr ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ kr, hckr⟩
          have hneDeg : p + q - 2 - (kr.1 : ℕ) - (kr.2 : ℕ) ≠ d₀ := by
            intro heq
            apply hnotSd
            change kr ∈ S.filter (fun kr ↦ p + q - 2 - (kr.1 : ℕ) - (kr.2 : ℕ) = d₀)
            exact Finset.mem_filter.mpr ⟨hkrS, heq⟩
          have hne : jordanChainPoly p q kr.1.1 kr.2.1 st = 0 := by
            by_contra hnz
            have hdeg := (jordanChainPoly_supp kr.1.2 kr.2.2 st hnz).1
            omega
          simp only [hne, smul_zero]
      exact hsub_eq
    · refine Finset.sum_eq_zero fun kr hkr ↦ ?_
      have hdegKr := (Finset.mem_filter.mp hkr).2
      have hne : jordanChainPoly p q kr.1.1 kr.2.1 st = 0 := by
        by_contra hnz
        have hdeg := (jordanChainPoly_supp kr.1.2 kr.2.2 st hnz).1
        omega
      simp only [Pi.smul_apply, smul_eq_mul, hne, mul_zero]
  have hcomm_fn : ∀ (k r : ℕ) (hk : k < min p q),
      jordanChainPoly p q k r =
        ((mulDiffXY p q) ^ k) (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k)) := by
    intro k r hk
    dsimp only [jordanChainPoly]
    induction r with
    | zero => simp
    | succ r ihr =>
      calc ((polyGridDeriv p q) ^ (r + 1)) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))
          = (polyGridDeriv p q)
              (((polyGridDeriv p q) ^ r) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))) := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = (polyGridDeriv p q)
              (((mulDiffXY p q) ^ k) (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))) := by
            rw [ihr]
        _ = ((mulDiffXY p q) ^ k)
              ((polyGridDeriv p q) (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))) := by
            refine polyGridDeriv_comm_mulDiffXY_pow _ fun st hst ↦ ?_
            have hres := polyGridDeriv_pow_jordanBaseTop_bound st hst
            omega
        _ = ((mulDiffXY p q) ^ k) (((polyGridDeriv p q) ^ (r + 1)) (jordanBaseTop p q k)) := by
            rw [pow_succ', mul_apply_eq_comp]
  have hnat_grid : ∀ (k r : ℕ), k < p → k < q → r < p + q - 2 * k - 1 →
      (p - k - 1) + (q - k - 1) = (p + q - 2 - 2 * k - r) + r := by
    intro k r hkp hkq hr
    have h1 : (p - k - 1) + (q - k - 1) = p + q - 2 - 2 * k := by omega
    have h2 : r ≤ p + q - 2 - 2 * k := by omega
    have h3 : (p + q - 2 - 2 * k - r) + r = p + q - 2 - 2 * k := by omega
    omega
  have hun_cancel : ∀ (j : ℕ) (kr : Σ k : Fin (min p q), Fin (p + q - 2 * (k : ℕ) - 1)),
      kr ∈ Sd → j ≤ k₁ →
        ((unDiffXY p q) ^ j) (jordanChainPoly p q kr.1.1 kr.2.1) =
          ((mulDiffXY p q) ^ ((kr.1 : ℕ) - j))
            (((polyGridDeriv p q) ^ (kr.2 : ℕ)) (jordanBaseTop p q kr.1.1)) := by
    intro j kr hkr hj
    let k : ℕ := (kr.1 : ℕ)
    let r : ℕ := (kr.2 : ℕ)
    have hkge : k₁ ≤ k := hminK kr hkr
    have hkp : k < p := (lt_min_iff.mp kr.1.2).1
    have hkq : k < q := (lt_min_iff.mp kr.1.2).2
    have hrlt : r < p + q - 2 * k - 1 := kr.2.2
    change ((unDiffXY p q) ^ j) (jordanChainPoly p q k r) =
      ((mulDiffXY p q) ^ (k - j)) (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))
    induction j with
    | zero =>
      simpa using hcomm_fn k r kr.1.2
    | succ j ihj =>
      rw [pow_succ', mul_apply_eq_comp, ihj (by omega)]
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ', mul_apply_eq_comp]
      refine unDiffXY_mulDiffXY _ fun st hvan ↦ ?_
      by_contra hnz
      have hbase' : ∀ ab : Fin p × Fin q, jordanBaseTop p q k ab ≠ 0 →
          (ab.1 : ℕ) + (ab.2 : ℕ) = (p + q - 2 - 2 * k - r) + r ∧
            (ab.1 : ℕ) ≤ p - k - 1 ∧ (ab.2 : ℕ) ≤ q - k - 1 := by
        intro ab hab; dsimp only [jordanBaseTop] at hab
        by_cases h : (ab.1 : ℕ) = p - k - 1 ∧ (ab.2 : ℕ) = q - k - 1
        swap; · simp [h] at hab
        have hsum_eq := hnat_grid k r hkp hkq hrlt
        exact ⟨by omega, by omega, by omega⟩
      have hmul' := mulDiffXY_pow_supp
        (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))
        (j := k - (j + 1)) (d := p + q - 2 - 2 * k - r)
        (sMax := p - k - 1) (tMax := q - k - 1)
        (by omega) (by omega)
        (fun ab hab ↦ ⟨(polyGridDeriv_pow_supp _ (fun u hu ↦
          ⟨(hbase' u hu).1, by omega, by omega⟩) ab hab).1,
          (polyGridDeriv_pow_jordanBaseTop_bound ab hab).1,
          (polyGridDeriv_pow_jordanBaseTop_bound ab hab).2⟩) st hnz
      omega
  have hafter_un := congrArg ((unDiffXY p q) ^ k₁) hdeg_sum
  rw [map_sum, map_zero] at hafter_un
  simp_rw [map_smul] at hafter_un
  have heval_after := congrArg (evalDiag (d₀ - k₁)) hafter_un
  rw [map_sum, map_zero] at heval_after
  simp_rw [map_smul] at heval_after
  rw [Finset.sum_eq_single kr₁] at heval_after
  · rw [hun_cancel k₁ kr₁ hkr₁ le_rfl, Nat.sub_self, pow_zero] at heval_after
    change c kr₁ • evalDiag (d₀ - k₁) (((polyGridDeriv p q) ^ r₁) (jordanBaseTop p q k₁)) = 0
      at heval_after
    have heval_nonzero :
        evalDiag (d₀ - k₁) (((polyGridDeriv p q) ^ r₁) (jordanBaseTop p q k₁)) ≠ 0 := by
      have hgen : ∀ (t : ℕ), t ≤ p + q - 2 * k₁ - 2 →
          ∃ C : ℂ, C ≠ 0 ∧
            evalDiag (p + q - 2 * k₁ - 2 - t)
              (((polyGridDeriv p q) ^ t) (jordanBaseTop p q k₁)) = C := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨((Nat.factorial (p - k₁ - 1) : ℂ)⁻¹) *
            ((Nat.factorial (q - k₁ - 1) : ℂ)⁻¹), ?_, ?_⟩
          · exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
              (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          · change evalDiag (p + q - 2 * k₁ - 2 - 0) (jordanBaseTop p q k₁) = _
            dsimp only [evalDiag, jordanBaseTop, LinearMap.coe_mk, AddHom.coe_mk]
            have hk1p : p - k₁ - 1 < p := by omega
            have hk1q : q - k₁ - 1 < q := by omega
            rw [Finset.sum_eq_single (⟨p - k₁ - 1, hk1p⟩, ⟨q - k₁ - 1, hk1q⟩)]
            · simp only [show p - k₁ - 1 + (q - k₁ - 1) = p + q - 2 * k₁ - 2 - 0 by omega,
                ↓reduceIte, and_self]
            · intro ab _ hne
              by_cases hd : (ab.1 : ℕ) + (ab.2 : ℕ) = p + q - 2 * k₁ - 2 - 0
              · by_cases h1 : (ab.1 : ℕ) = p - k₁ - 1 ∧ (ab.2 : ℕ) = q - k₁ - 1
                · exfalso; apply hne; ext <;> simp [h1.1, h1.2]
                · simp only [hd, h1, ↓reduceIte]
              · simp only [hd, ↓reduceIte]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        | succ t iht =>
          obtain ⟨C, hC0, hCeq⟩ := iht (by omega)
          have hstep := evalDiag_polyGridDeriv
            (e := p + q - 2 * k₁ - 2 - (t + 1))
            (((polyGridDeriv p q) ^ t) (jordanBaseTop p q k₁))
          have hidx : p + q - 2 * k₁ - 2 - (t + 1) + 1 = p + q - 2 * k₁ - 2 - t := by omega
          rw [hidx, hCeq] at hstep
          rw [pow_succ', mul_apply_eq_comp]
          refine ⟨(((p + q - 2 * k₁ - 2 - (t + 1) : ℕ) : ℂ) + 1) * C,
            mul_ne_zero ?_ hC0, hstep⟩
          exact_mod_cast (show (p + q - 2 * k₁ - 2 - (t + 1)) + 1 ≠ 0 by omega)
      have hr1le : r₁ ≤ p + q - 2 * k₁ - 2 := by omega
      obtain ⟨C, hC0, hCeq⟩ := hgen r₁ hr1le
      have hd1 : d₀ - k₁ = p + q - 2 * k₁ - 2 - r₁ := by omega
      rw [hd1, hCeq]
      exact hC0
    have hckr₁ : c kr₁ = 0 :=
      (smul_eq_zero.mp heval_after).resolve_right heval_nonzero
    exact (Finset.mem_filter.mp hkr₁S).2 hckr₁
  · intro kr hkr hne
    rw [hun_cancel k₁ kr hkr le_rfl]
    let k : ℕ := (kr.1 : ℕ)
    let r : ℕ := (kr.2 : ℕ)
    have hkp : k < p := (lt_min_iff.mp kr.1.2).1
    have hkq : k < q := (lt_min_iff.mp kr.1.2).2
    have hrlt : r < p + q - 2 * k - 1 := kr.2.2
    have hdegKr : p + q - 2 - k - r = d₀ := (Finset.mem_filter.mp hkr).2
    have hkgt : k₁ < k := by
      have hkge : k₁ ≤ k := hminK kr hkr
      have hkeq : k₁ ≠ k := by
        intro hkeq
        apply hne
        have hkfin : kr.1 = kr₁.1 := Fin.ext hkeq.symm
        rcases kr with ⟨k', r'⟩
        rcases kr₁ with ⟨k₁', r₁'⟩
        dsimp only at hkfin
        subst hkfin
        have hrval : (r' : ℕ) = (r₁' : ℕ) := by
          dsimp only [k₁, r₁, k, r] at hkr₁Deg hdegKr hrlt hr₁lt
          have h1 : (r' : ℕ) ≤ p + q - 2 - (k' : ℕ) := by omega
          have h2 : (r₁' : ℕ) ≤ p + q - 2 - (k' : ℕ) := by omega
          omega
        exact congrArg (Sigma.mk k') (Fin.ext hrval)
      omega
    have hsub : k - k₁ = (k - k₁ - 1) + 1 := by omega
    change c kr • evalDiag (d₀ - k₁)
      (((mulDiffXY p q) ^ (k - k₁)) (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))) = 0
    rw [hsub, pow_succ', mul_apply_eq_comp]
    have h0 : evalDiag (d₀ - k₁)
        (mulDiffXY p q (((mulDiffXY p q) ^ (k - k₁ - 1))
          (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k)))) = 0 := by
      have hd0 : d₀ - k₁ = (p + q - 2 - 2 * k - r + (k - k₁ - 1)) + 1 := by
        have h1 : (p + q - 2 - 2 * k - r) + r = p + q - 2 - 2 * k := by omega
        have h2 : (p + q - 2 - 2 * k) + k = p + q - 2 - k := by omega
        have h3 : (p + q - 2 - k - r) + r = p + q - 2 - k := by omega
        have h4 : (k - k₁ - 1) + 1 + k₁ = k := by omega
        have h5 : (d₀ - k₁) + k₁ = d₀ := by omega
        omega
      rw [hd0]
      refine evalDiag_mulDiffXY _ fun st hst ↦ ?_
      have hbase' : ∀ ab : Fin p × Fin q, jordanBaseTop p q k ab ≠ 0 →
          (ab.1 : ℕ) + (ab.2 : ℕ) = (p + q - 2 - 2 * k - r) + r ∧
            (ab.1 : ℕ) ≤ p - k - 1 ∧ (ab.2 : ℕ) ≤ q - k - 1 := by
        intro ab hab; dsimp only [jordanBaseTop] at hab
        by_cases h : (ab.1 : ℕ) = p - k - 1 ∧ (ab.2 : ℕ) = q - k - 1
        swap; · simp [h] at hab
        have hsum_eq := hnat_grid k r hkp hkq hrlt
        exact ⟨by omega, by omega, by omega⟩
      have hmul' := mulDiffXY_pow_supp
        (((polyGridDeriv p q) ^ r) (jordanBaseTop p q k))
        (j := k - k₁ - 1) (d := p + q - 2 - 2 * k - r)
        (sMax := p - k - 1) (tMax := q - k - 1)
        (by omega) (by omega)
        (fun ab hab ↦ ⟨(polyGridDeriv_pow_supp _ (fun u hu ↦
          ⟨(hbase' u hu).1, by omega, by omega⟩) ab hab).1,
          (polyGridDeriv_pow_jordanBaseTop_bound ab hab).1,
          (polyGridDeriv_pow_jordanBaseTop_bound ab hab).2⟩) st hst
      obtain ⟨hdeg, hs1, hs2⟩ := hmul'
      have hlt_bounds : p - k - 1 + (k - k₁ - 1) < p - 1 ∧ q - k - 1 + (k - k₁ - 1) < q - 1 := by
        have h1 : p - k - 1 + (k - k₁ - 1) = p - k₁ - 2 := by omega
        have h2 : q - k - 1 + (k - k₁ - 1) = q - k₁ - 2 := by omega
        omega
      exact ⟨hdeg, by omega, by omega⟩
    rw [h0, smul_zero]
  · intro hmem; exact False.elim (hmem hkr₁)

/-- The Jordan chain lengths `p + q - 2 * k - 1` for `k < min p q` sum to `p * q`. -/
theorem sum_min_jordanSizes (p q : ℕ) :
    ∑ k : Fin (min p q), (p + q - 2 * (k : ℕ) - 1) = ∏ s : Fin 2, ![p, q] s := by
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.sum_univ_eq_sum_range (fun k ↦ p + q - 2 * k - 1) (min p q)]
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq]
    have haux : ∀ m ≤ p, ∑ k ∈ Finset.range m, (p + q - 2 * k - 1) = m * (p + q - m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm (by omega)]
        have h1 : p + q - m = (p + q - (m + 1)) + 1 := by omega
        have h2 : p + q - 2 * m - 1 = (p + q - (m + 1)) - m := by omega
        have h3 : m ≤ p + q - (m + 1) := by omega
        rw [h1, h2]
        calc m * ((p + q - (m + 1)) + 1) + ((p + q - (m + 1)) - m)
            = m * (p + q - (m + 1)) + (m + ((p + q - (m + 1)) - m)) := by ring
          _ = m * (p + q - (m + 1)) + (p + q - (m + 1)) := by rw [Nat.add_sub_of_le h3]
          _ = (m + 1) * (p + q - (m + 1)) := by ring
    rw [haux p le_rfl, Nat.add_sub_cancel_left]
  · rw [min_eq_right hqp]
    have haux : ∀ m ≤ q, ∑ k ∈ Finset.range m, (p + q - 2 * k - 1) = m * (p + q - m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm (by omega)]
        have h1 : p + q - m = (p + q - (m + 1)) + 1 := by omega
        have h2 : p + q - 2 * m - 1 = (p + q - (m + 1)) - m := by omega
        have h3 : m ≤ p + q - (m + 1) := by omega
        rw [h1, h2]
        calc m * ((p + q - (m + 1)) + 1) + ((p + q - (m + 1)) - m)
            = m * (p + q - (m + 1)) + (m + ((p + q - (m + 1)) - m)) := by ring
          _ = m * (p + q - (m + 1)) + (p + q - (m + 1)) := by rw [Nat.add_sub_of_le h3]
          _ = (m + 1) * (p + q - (m + 1)) := by ring
    rw [haux q le_rfl, Nat.add_sub_cancel_right, mul_comm]

/-- Dimension of `LinearMap.ker ((polyGridDeriv p q) ^ m)` expressed as the sum of truncated
Jordan block sizes `min m (p + q - 2 * k - 1)` over `k < min p q`. -/
theorem finrank_ker_polyGridDeriv_pow (p q m : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((polyGridDeriv p q) ^ m)) =
      ∑ k : Fin (min p q), min m (p + q - 2 * (k : ℕ) - 1) := by
  let Idx := Σ k : Fin (min p q), Fin (p + q - 2 * (k : ℕ) - 1)
  have hcard : Fintype.card Idx = Module.finrank ℂ (Fin p × Fin q → ℂ) := by
    simp [Idx, Fintype.card_sigma, sum_min_jordanSizes, Fin.prod_univ_two]
  let B : Module.Basis Idx ℂ (Fin p × Fin q → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_jordanChainPoly p q) hcard
  let KSet : Finset Idx := Finset.univ.filter fun kr ↦
    p + q - 2 * (kr.1 : ℕ) - 1 ≤ m + (kr.2 : ℕ)
  let RSet : Finset Idx := Finset.univ.filter fun kr ↦
    m + (kr.2 : ℕ) < p + q - 2 * (kr.1 : ℕ) - 1
  have hnilK : ∀ kr ∈ KSet, ((polyGridDeriv p q) ^ m) (B kr) = 0 := by
    intro kr hkr
    let k : ℕ := (kr.1 : ℕ)
    let r : ℕ := (kr.2 : ℕ)
    have hle : p + q - 2 * k - 1 ≤ m + r := (Finset.mem_filter.mp hkr).2
    have hpow : m + r = (m + r - (p + q - 2 * k - 1)) + (p + q - 2 * k - 1) := by omega
    dsimp only [B]
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    dsimp only [jordanChainPoly]
    have htop := jordanChainPoly_top_zero kr.1.2
    dsimp only [jordanChainPoly] at htop
    rw [pow_zero] at htop
    change ((polyGridDeriv p q) ^ (p + q - 2 * k - 1))
      (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)) = 0 at htop
    change ((polyGridDeriv p q) ^ m)
      (((polyGridDeriv p q) ^ r) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))) = 0
    calc ((polyGridDeriv p q) ^ m)
          (((polyGridDeriv p q) ^ r) (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)))
        = ((polyGridDeriv p q) ^ (m + r))
            (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)) := by
          rw [← mul_apply_eq_comp, ← pow_add]
      _ = ((polyGridDeriv p q) ^ ((m + r - (p + q - 2 * k - 1)) + (p + q - 2 * k - 1)))
            (((mulDiffXY p q) ^ k) (jordanBaseTop p q k)) := by
          rw [← hpow]
      _ = ((polyGridDeriv p q) ^ (m + r - (p + q - 2 * k - 1)))
            (((polyGridDeriv p q) ^ (p + q - 2 * k - 1))
              (((mulDiffXY p q) ^ k) (jordanBaseTop p q k))) := by
          rw [pow_add, mul_apply_eq_comp]
      _ = 0 := by
          rw [htop, map_zero]
  have hker_eq : LinearMap.ker ((polyGridDeriv p q) ^ m) =
      Submodule.span ℂ (B '' (KSet : Set Idx)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hdecomp := B.sum_repr x
      have hsplit : x =
          (∑ kr ∈ KSet, B.repr x kr • B kr) + (∑ kr ∈ RSet, B.repr x kr • B kr) := by
        conv_lhs => rw [← hdecomp]
        have hunion : (Finset.univ : Finset Idx) = KSet ∪ RSet := by
          ext kr; simp [KSet, RSet]; omega
        have hdisj : Disjoint KSet RSet := by
          rw [Finset.disjoint_filter]; intro kr _ h1 h2; omega
        rw [hunion, Finset.sum_union hdisj]
      have hKmem : (∑ kr ∈ KSet, B.repr x kr • B kr) ∈
          Submodule.span ℂ (B '' (KSet : Set Idx)) := by
        refine Submodule.sum_mem _ fun kr hkr ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨kr, hkr, rfl⟩
      have hRzero : ∀ kr ∈ RSet, B.repr x kr = 0 := by
        have happly := congrArg ((polyGridDeriv p q) ^ m) hsplit
        rw [hx, map_add, map_sum, map_sum] at happly
        have hK0 : ∑ kr ∈ KSet, ((polyGridDeriv p q) ^ m) (B.repr x kr • B kr) = 0 := by
          refine Finset.sum_eq_zero fun kr hkr ↦ ?_
          rw [map_smul, hnilK kr hkr, smul_zero]
        rw [hK0, zero_add] at happly
        let φ : Idx → Idx := fun kr ↦
          if hR : kr ∈ RSet then
            ⟨kr.1, ⟨m + (kr.2 : ℕ), (Finset.mem_filter.mp hR).2⟩⟩
          else kr
        have hφ_inj : Set.InjOn φ (RSet : Set Idx) := by
          intro kr₁ h1 kr₂ h2 heq
          have h1' : kr₁ ∈ RSet := h1
          have h2' : kr₂ ∈ RSet := h2
          simp only [φ, h1', h2', ↓reduceDIte] at heq
          rcases kr₁ with ⟨k₁', r₁'⟩
          rcases kr₂ with ⟨k₂', r₂'⟩
          have hk : k₁' = k₂' := (Sigma.mk.inj_iff.mp heq).1
          subst hk
          have hr : (⟨m + (r₁' : ℕ), _⟩ : Fin (p + q - 2 * (k₁' : ℕ) - 1)) =
              ⟨m + (r₂' : ℕ), _⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hval : m + (r₁' : ℕ) = m + (r₂' : ℕ) := congrArg Fin.val hr
          congr 1
          exact Fin.ext (Nat.add_left_cancel hval)
        have hRshift :
            ∑ kr ∈ RSet, ((polyGridDeriv p q) ^ m) (B.repr x kr • B kr) =
              ∑ kr' ∈ RSet.image φ,
                (∑ kr ∈ RSet with φ kr = kr', B.repr x kr) • B kr' := by
          rw [Finset.sum_image hφ_inj]
          refine Finset.sum_congr rfl fun kr hkr ↦ ?_
          rw [Finset.sum_eq_single kr]
          · rw [map_smul]
            congr 1
            simp only [B, φ, hkr, ↓reduceDIte, coe_basisOfLinearIndependentOfCardEqFinrank']
            dsimp only [jordanChainPoly]
            rw [← mul_apply_eq_comp, ← pow_add]
          · intro kr' hkr' hne
            have hkr'R : kr' ∈ RSet := (Finset.mem_filter.mp hkr').1
            have hφeq : φ kr' = φ kr := (Finset.mem_filter.mp hkr').2
            exact False.elim (hne (hφ_inj hkr'R hkr hφeq))
          · intro hmem
            exact False.elim (hmem (Finset.mem_filter.mpr ⟨hkr, rfl⟩))
        rw [hRshift] at happly
        have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent
          (fun kr' : Idx ↦
            if kr' ∈ RSet.image φ then ∑ kr ∈ RSet with φ kr = kr', B.repr x kr else 0)
        have hsum0 : ∑ kr' : Idx,
            (if kr' ∈ RSet.image φ then ∑ kr ∈ RSet with φ kr = kr', B.repr x kr else 0) •
              B kr' = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ (RSet.image φ))
            (fun kr' _ hnot ↦ by simp [hnot])]
          refine (Finset.sum_congr rfl fun kr' hkr' ↦ by simp [hkr']).trans happly.symm
        have hcoeff0 := hlin hsum0
        intro kr hkr
        have himg : φ kr ∈ RSet.image φ := Finset.mem_image_of_mem φ hkr
        have hc := hcoeff0 (φ kr)
        simp only [himg, ↓reduceIte] at hc
        rw [Finset.sum_eq_single kr] at hc
        · exact hc
        · intro kr' hkr' hne
          have hkr'R : kr' ∈ RSet := (Finset.mem_filter.mp hkr').1
          have hφeq : φ kr' = φ kr := (Finset.mem_filter.mp hkr').2
          exact False.elim (hne (hφ_inj hkr'R hkr hφeq))
        · intro hmem
          exact False.elim (hmem (Finset.mem_filter.mpr ⟨hkr, rfl⟩))
      have hR0 : ∑ kr ∈ RSet, B.repr x kr • B kr = 0 :=
        Finset.sum_eq_zero fun kr hkr ↦ by simp [hRzero kr hkr]
      rw [hsplit, hR0, add_zero]
      exact hKmem
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨kr, hkr, rfl⟩
      exact LinearMap.mem_ker.mpr (hnilK kr hkr)
  rw [hker_eq]
  have hlinK : LinearIndependent ℂ (fun x : (KSet : Set Idx) ↦ B x.1) :=
    B.linearIndependent.comp (fun x : (KSet : Set Idx) ↦ (x : Idx)) (fun _ _ h ↦ Subtype.ext h)
  have hrange : Set.range (fun x : (KSet : Set Idx) ↦ B x.1) = B '' (KSet : Set Idx) :=
    Set.image_eq_range B (KSet : Set Idx) |>.symm
  rw [← hrange, finrank_span_eq_card hlinK]
  change Fintype.card KSet = ∑ k : Fin (min p q), min m (p + q - 2 * (k : ℕ) - 1)
  rw [Fintype.card_coe]
  simp only [KSet, Finset.card_filter, Idx, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ if p + q - 2 * (k : ℕ) - 1 ≤ m + r then 1 else 0)
    (p + q - 2 * (k : ℕ) - 1)]
  generalize p + q - 2 * (k : ℕ) - 1 = L
  rcases le_total L m with hLm | hmL
  · have h1 : ∀ r ∈ Finset.range L,
        (if L ≤ m + r then 1 else 0) = 1 :=
      fun r _ ↦ ite_eq_left_iff.mpr (fun _ ↦ by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      min_eq_right hLm]
  · have hsub : L = (L - m) + m := by omega
    rw [hsub, Finset.sum_range_add]
    have h1 : ∀ r ∈ Finset.range (L - m),
        (if (L - m) + m ≤ m + r then 1 else 0) = 0 := by
      intro r hr; rw [Finset.mem_range] at hr
      exact ite_eq_right_iff.mpr (fun _ ↦ by omega)
    have h2 : ∀ r ∈ Finset.range m,
        (if (L - m) + m ≤ m + ((L - m) + r) then 1 else 0) = 1 :=
      fun r _ ↦ ite_eq_left_iff.mpr (fun _ ↦ by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, ← hsub, min_eq_left hmL]

end PolyGridModel

end Papers.arxiv_2302_03160
