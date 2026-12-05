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

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Perm.Coxeter
public import Papers.arxiv_2308_10387.Interpolation

/-!
# Modified Ariki-Koike Algebras: Definitions and Universal API

This module defines the modified Ariki-Koike algebra (Shoji's algebra)
$\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$ over a commutative ring $R$ associated with an
invertible parameter $q \in R^\times$ and tuple $u : \mathrm{Fin}\ r \to R$ whose Vandermonde
determinant $\Delta = \prod_{i > j} (u_i - u_j)$ is invertible in $R$.

## Main declarations

- `Papers.arxiv_2308_10387.ModifiedArikiKoikeAlgebra`: the modified Ariki-Koike algebra
  $\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$ constructed as a quotient of a free $R$-algebra.
- `Papers.arxiv_2308_10387.t`, `Papers.arxiv_2308_10387.T`,
  `Papers.arxiv_2308_10387.B`, `Papers.arxiv_2308_10387.Tw`: canonical generators,
  commutation elements $B_j$, and Iwahori-Hecke elements $T_w$ for $w \in \mathfrak{S}(n)$.
- `Papers.arxiv_2308_10387.lift`: universal $R$-algebra homomorphism out of
  $\mathcal{H}_{n,r}$.
- `Papers.arxiv_2308_10387.heckeHom`, `Papers.arxiv_2308_10387.polySubalgebra`,
  `Papers.arxiv_2308_10387.polyEvalHom`: canonical homomorphisms from the Iwahori-Hecke algebra
  and polynomial algebra $R[X_1, \ldots, X_n]$.

## Source correspondence

- `arXiv:2308.10387`, Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10387

open Polynomial MvPolynomial Matrix TauCeti TauCeti.BraidGroup

section AlgebraDefinition

/-- Formal generator index for $\mathcal{H}_{n,r}$: `Sum.inl i` represents $t_i$ ($i \in [1, n]$)
and `Sum.inr j` represents $T_j$ ($j \in [1, n - 1]$). -/
abbrev Gen (n : ℕ) : Type := Fin n ⊕ Fin (n - 1)

section FreeHelpers

variable {r : ℕ}

/-- Defining relations of the modified Ariki-Koike algebra
$\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$. -/
inductive Rel (R : Type*) [CommRing R] (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    FreeAlgebra R (Gen n) → FreeAlgebra R (Gen n) → Prop
  | quad (i : Fin (n - 1)) :
      Rel R q u hΔ n
        ((FreeAlgebra.ι R (Sum.inr i) - algebraMap R _ (q : R)) *
          (FreeAlgebra.ι R (Sum.inr i) + algebraMap R _ (↑q⁻¹ : R)))
        0
  | cyclotomic (i : Fin n) :
      Rel R q u hΔ n
        (((List.finRange r).map fun m ↦
          FreeAlgebra.ι R (Sum.inl i) - algebraMap R _ (u m)).prod)
        0
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
  | T_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr i) * FreeAlgebra.ι R (Sum.inr j))
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inr i))
  | t_comm (i j : Fin n) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inl i) * FreeAlgebra.ι R (Sum.inl j))
        (FreeAlgebra.ι R (Sum.inl j) * FreeAlgebra.ι R (Sum.inl i))
  | T_t_comm {j : Fin (n - 1)} {k : Fin n} (hk₁ : k ≠ strand j) (hk₂ : k ≠ strandSucc j) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl k))
        (FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inr j))
  | T_t_succ (j : Fin (n - 1)) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl (strandSucc j)))
        (FreeAlgebra.ι R (Sum.inl (strand j)) * FreeAlgebra.ι R (Sum.inr j) +
          (↑(hΔ.unit ^ 2)⁻¹ : R) •
            ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
              ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
                (Polynomial.aeval (FreeAlgebra.ι R (Sum.inl (strand j))) (interpPoly u hΔ c₁) *
                  Polynomial.aeval (FreeAlgebra.ι R (Sum.inl (strandSucc j)))
                    (interpPoly u hΔ c₂)))
  | T_t_self (j : Fin (n - 1)) :
      Rel R q u hΔ n
        (FreeAlgebra.ι R (Sum.inr j) * FreeAlgebra.ι R (Sum.inl (strand j)))
        (FreeAlgebra.ι R (Sum.inl (strandSucc j)) * FreeAlgebra.ι R (Sum.inr j) -
          (↑(hΔ.unit ^ 2)⁻¹ : R) •
            ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
              ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
                (Polynomial.aeval (FreeAlgebra.ι R (Sum.inl (strand j))) (interpPoly u hΔ c₁) *
                  Polynomial.aeval (FreeAlgebra.ι R (Sum.inl (strandSucc j)))
                    (interpPoly u hΔ c₂)))

end FreeHelpers

/-- The modified Ariki-Koike algebra (Shoji's algebra) $\mathcal{H}_{n,r}(R, q, u_1, \ldots, u_r)$
over a commutative ring $R$. -/
@[expose] def ModifiedArikiKoikeAlgebra (R : Type*) [CommRing R] {r : ℕ} (q : Rˣ)
    (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) : Type _ :=
  RingQuot (Rel R q u hΔ n)

section BasicAPI

variable {R : Type*} [CommRing R] {r : ℕ} {q : Rˣ} {u : Fin r → R}
  {hΔ : IsUnit (vandermondeDet u)} {n : ℕ}

/-- Ring structure on $\mathcal{H}_{n,r}$. -/
instance instRing : Ring (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Ring (RingQuot (Rel R q u hΔ n)))

/-- Inhabited structure on $\mathcal{H}_{n,r}$. -/
instance instInhabited : Inhabited (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R q u hΔ n)))

/-- Scalar algebra structure over any commutative semiring mapping to $R$. -/
instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstanceAs (Algebra S (RingQuot (Rel R q u hΔ n)))

/-- Canonical $R$-algebra structure on $\mathcal{H}_{n,r}$. -/
instance instAlgebra : Algebra R (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstance

/-- Scalar tower compatibility on $\mathcal{H}_{n,r}$. -/
instance instIsScalarTower {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀] [SMul S T₀]
    [Algebra S R] [Algebra T₀ R] [IsScalarTower S T₀ R] :
    IsScalarTower S T₀ (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstanceAs (IsScalarTower S T₀ (RingQuot (Rel R q u hΔ n)))

/-- Commuting scalar actions on $\mathcal{H}_{n,r}$. -/
instance instSMulCommClass {S T₀ : Type*} [CommSemiring S] [CommSemiring T₀]
    [Algebra S R] [Algebra T₀ R] :
    SMulCommClass S T₀ (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  inferInstanceAs (SMulCommClass S T₀ (RingQuot (Rel R q u hΔ n)))

/-- Quotient $R$-algebra homomorphism from the free algebra onto $\mathcal{H}_{n,r}$. -/
def mkAlgHom (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    FreeAlgebra R (Gen n) →ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  RingQuot.mkAlgHom R (Rel R q u hΔ n)

theorem mkAlgHom_surjective :
    Function.Surjective (mkAlgHom q u hΔ n) :=
  RingQuot.mkAlgHom_surjective R (Rel R q u hΔ n)

theorem mkAlgHom_rel {x y : FreeAlgebra R (Gen n)} (h : Rel R q u hΔ n x y) :
    mkAlgHom q u hΔ n x = mkAlgHom q u hΔ n y :=
  RingQuot.mkAlgHom_rel R h

/-- Polynomial generator $t_i \in \mathcal{H}_{n,r}$ for $i \in \mathrm{Fin}\ n$. -/
def t (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (i : Fin n) :
    ModifiedArikiKoikeAlgebra R q u hΔ n :=
  mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i))

theorem t_def (i : Fin n) :
    t q u hΔ i = mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i)) := by
  rfl

@[simp]
theorem mkAlgHom_ι_inl (i : Fin n) :
    mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inl i)) = t q u hΔ i := by
  rfl

/-- Iwahori-Hecke generator $T_j \in \mathcal{H}_{n,r}$ for $j \in \mathrm{Fin}\ (n - 1)$. -/
def T (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ} (j : Fin (n - 1)) :
    ModifiedArikiKoikeAlgebra R q u hΔ n :=
  mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j))

theorem T_def (j : Fin (n - 1)) :
    T q u hΔ j = mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j)) := by
  rfl

@[simp]
theorem mkAlgHom_ι_inr (j : Fin (n - 1)) :
    mkAlgHom q u hΔ n (FreeAlgebra.ι R (Sum.inr j)) = T q u hΔ j := by
  rfl

/-- The commutation element
$B_j = -\Delta^{-2} \sum_{c_1 < c_2} (u_{c_2} - u_{c_1})(q - q^{-1}) F_{c_1}(t_j) F_{c_2}(t_{j+1})$
in $\mathcal{H}_{n,r}$. -/
noncomputable def B (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (j : Fin (n - 1)) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  -((↑(hΔ.unit ^ 2)⁻¹ : R) •
    ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
      ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
        (Polynomial.aeval (t q u hΔ (strand j)) (interpPoly u hΔ c₁) *
          Polynomial.aeval (t q u hΔ (strandSucc j)) (interpPoly u hΔ c₂)))

theorem B_def (j : Fin (n - 1)) :
    B q u hΔ j =
      -((↑(hΔ.unit ^ 2)⁻¹ : R) •
        ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
          ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
            (Polynomial.aeval (t q u hΔ (strand j)) (interpPoly u hΔ c₁) *
              Polynomial.aeval (t q u hΔ (strandSucc j)) (interpPoly u hΔ c₂))) := by
  rfl

/-- Quadratic relation $(T_i - q)(T_i + q^{-1}) = 0$. -/
theorem T_sub_q_mul_T_add_q_inv (i : Fin (n - 1)) :
    (T q u hΔ i - algebraMap R _ (q : R)) * (T q u hΔ i + algebraMap R _ (↑q⁻¹ : R)) = 0 := by
  simpa [map_mul, map_sub, map_add] using mkAlgHom_rel (Rel.quad (u := u) (hΔ := hΔ) i)

/-- Expanded quadratic relation $T_i^2 = (q - q^{-1}) T_i + 1$. -/
@[simp]
theorem T_mul_self (i : Fin (n - 1)) :
    T q u hΔ i * T q u hΔ i = ((q : R) - ↑q⁻¹) • T q u hΔ i + 1 := by
  have h := T_sub_q_mul_T_add_q_inv (q := q) (u := u) (hΔ := hΔ) i
  have hq : algebraMap R (ModifiedArikiKoikeAlgebra R q u hΔ n) (q : R) *
      algebraMap R _ (↑q⁻¹ : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hexp :
      (T q u hΔ i - algebraMap R _ (q : R)) * (T q u hΔ i + algebraMap R _ (↑q⁻¹ : R)) =
        T q u hΔ i * T q u hΔ i - (((q : R) - ↑q⁻¹) • T q u hΔ i + 1) := by
    rw [sub_mul, mul_add, mul_add, ← Algebra.commutes _ (T q u hΔ i), Algebra.smul_def, map_sub,
      sub_mul, hq]
    abel
  exact sub_eq_zero.mp (hexp ▸ h)

/-- Polynomial relation $(t_i - u_1) \cdots (t_i - u_r) = 0$. -/
theorem prod_t_sub_u (i : Fin n) :
    ((List.finRange r).map fun m ↦ t q u hΔ i - algebraMap R _ (u m)).prod = 0 := by
  have h := mkAlgHom_rel (Rel.cyclotomic (q := q) (u := u) (hΔ := hΔ) i)
  rw [map_list_prod, map_zero, List.map_map] at h
  convert h using 2
  ext m
  simp

private theorem prod_fin_eq_list_finRange_prod {M : Type*} [CommMonoid M] (f : Fin r → M) :
    ∏ m : Fin r, f m = ((List.finRange r).map f).prod := by
  rw [← List.prod_toFinset _ (List.nodup_finRange r)]
  congr 1
  ext m
  simp

/-- Evaluation of the nodal polynomial $\prod_{m=1}^r (X - u_m)$ at $t_i$ vanishes. -/
theorem aeval_prod_X_sub_C_t (i : Fin n) :
    Polynomial.aeval (t q u hΔ i) (∏ m : Fin r, (Polynomial.X - Polynomial.C (u m))) = 0 := by
  rw [prod_fin_eq_list_finRange_prod, map_list_prod, List.map_map]
  convert prod_t_sub_u (q := q) (u := u) (hΔ := hΔ) i using 2
  ext m
  simp [Polynomial.aeval_X, Polynomial.aeval_C]

/-- Degree-$r$ power identity $t_i^r = \sum_{k=0}^{r-1} (-1)^{r - k + 1} \sigma_{r - k} t_i^k$. -/
theorem t_pow_r_eq_sum_esymm (i : Fin n) :
    t q u hΔ i ^ r =
      ∑ k ∈ Finset.range r,
        ((-1 : R) ^ (r - k + 1) * esymmVal u (r - k)) • t q u hΔ i ^ k := by
  have h0 := aeval_prod_X_sub_C_t (q := q) (u := u) (hΔ := hΔ) i
  rw [prod_X_sub_C_eq_sum_esymmVal u, map_sum] at h0
  have hflip := Finset.sum_range_reflect
    (fun k ↦ (Polynomial.aeval (t q u hΔ i))
      (Polynomial.C ((-1 : R) ^ (r - k) * esymmVal u (r - k)) * Polynomial.X ^ k))
    (r + 1)
  simp only [Nat.add_sub_cancel] at hflip
  have hsum :
      ∑ j ∈ Finset.range (r + 1),
        (Polynomial.aeval (t q u hΔ i))
          (Polynomial.C ((-1 : R) ^ j * esymmVal u j) * Polynomial.X ^ (r - j)) =
      ∑ k ∈ Finset.range (r + 1),
        ((-1 : R) ^ (r - k) * esymmVal u (r - k)) • t q u hΔ i ^ k := by
    calc
      ∑ j ∈ Finset.range (r + 1),
          (Polynomial.aeval (t q u hΔ i))
            (Polynomial.C ((-1 : R) ^ j * esymmVal u j) * Polynomial.X ^ (r - j))
        = ∑ j ∈ Finset.range (r + 1),
            (Polynomial.aeval (t q u hΔ i))
              (Polynomial.C ((-1 : R) ^ (r - (r - j)) * esymmVal u (r - (r - j))) *
                Polynomial.X ^ (r - j)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hsub : r - (r - j) = j := by omega
          rw [hsub]
      _ = ∑ k ∈ Finset.range (r + 1),
            (Polynomial.aeval (t q u hΔ i))
              (Polynomial.C ((-1 : R) ^ (r - k) * esymmVal u (r - k)) * Polynomial.X ^ k) := hflip
      _ = ∑ k ∈ Finset.range (r + 1),
            ((-1 : R) ^ (r - k) * esymmVal u (r - k)) • t q u hΔ i ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Algebra.smul_def]
  rw [hsum, Finset.sum_range_succ, Nat.sub_self, pow_zero, esymmVal_zero, one_mul, one_smul,
    add_comm] at h0
  rw [eq_neg_of_add_eq_zero_left h0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

/-- Braid relation $T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}$. -/
theorem T_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    T q u hΔ i * T q u hΔ j * T q u hΔ i = T q u hΔ j * T q u hΔ i * T q u hΔ j := by
  rcases h with hij | hji
  · simpa [map_mul] using mkAlgHom_rel (Rel.braid (q := q) (u := u) (hΔ := hΔ) hij)
  · symm
    simpa [map_mul] using mkAlgHom_rel (Rel.braid (q := q) (u := u) (hΔ := hΔ) hji)

/-- Distant Hecke generators commute: $T_i T_j = T_j T_i$ for $|i - j| \ge 2$. -/
theorem T_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    T q u hΔ i * T q u hΔ j = T q u hΔ j * T q u hΔ i := by
  simpa [map_mul] using mkAlgHom_rel (Rel.T_comm (q := q) (u := u) (hΔ := hΔ) h)

/-- Polynomial generators commute: $t_i t_j = t_j t_i$. -/
theorem t_comm (i j : Fin n) :
    t q u hΔ i * t q u hΔ j = t q u hΔ j * t q u hΔ i := by
  simpa [map_mul] using mkAlgHom_rel (Rel.t_comm (q := q) (u := u) (hΔ := hΔ) i j)

/-- Commutation $T_j t_k = t_k T_j$ for $k \notin \{j, j + 1\}$. -/
theorem T_t_comm {j : Fin (n - 1)} {k : Fin n} (hk₁ : k ≠ strand j) (hk₂ : k ≠ strandSucc j) :
    T q u hΔ j * t q u hΔ k = t q u hΔ k * T q u hΔ j := by
  simpa [map_mul] using mkAlgHom_rel (Rel.T_t_comm (q := q) (u := u) (hΔ := hΔ) hk₁ hk₂)

private theorem algHom_aeval {A B₀ : Type*} [Ring A] [Ring B₀] [Algebra R A] [Algebra R B₀]
    (F : A →ₐ[R] B₀) (x : A) (P : R[X]) :
    F (Polynomial.aeval x P) = Polynomial.aeval (F x) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Mixed relation $T_j t_{j+1} = t_j T_j - B_j$. -/
theorem T_mul_t_strandSucc (j : Fin (n - 1)) :
    T q u hΔ j * t q u hΔ (strandSucc j) =
      t q u hΔ (strand j) * T q u hΔ j - B q u hΔ j := by
  have h := mkAlgHom_rel (Rel.T_t_succ (q := q) (u := u) (hΔ := hΔ) j)
  simp only [map_mul, map_add, map_smul, map_sum, algHom_aeval,
    mkAlgHom_ι_inl, mkAlgHom_ι_inr] at h
  rw [h, B_def, sub_neg_eq_add]

/-- Mixed relation $T_j t_j = t_{j+1} T_j + B_j$. -/
theorem T_mul_t_strand (j : Fin (n - 1)) :
    T q u hΔ j * t q u hΔ (strand j) =
      t q u hΔ (strandSucc j) * T q u hΔ j + B q u hΔ j := by
  have h := mkAlgHom_rel (Rel.T_t_self (q := q) (u := u) (hΔ := hΔ) j)
  simp only [map_mul, map_sub, map_smul, map_sum, algHom_aeval,
    mkAlgHom_ι_inl, mkAlgHom_ι_inr] at h
  rw [h, B_def, ← sub_eq_add_neg]

/-- Universal property of $\mathcal{H}_{n,r}$: specifying commuting degree-$r$ elements $f_t$
and Iwahori-Hecke elements $f_T$ satisfying the mixed commutation relations determines a unique
$R$-algebra homomorphism out of $\mathcal{H}_{n,r}$. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fT : Fin (n - 1) → A)
    (hquad : ∀ i : Fin (n - 1),
      (fT i - algebraMap R A (q : R)) * (fT i + algebraMap R A (↑q⁻¹ : R)) = 0)
    (hcyc : ∀ i : Fin n,
      ((List.finRange r).map fun m ↦ ft i - algebraMap R A (u m)).prod = 0)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fT i * fT j * fT i = fT j * fT i * fT j)
    (hTcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fT i * fT j = fT j * fT i)
    (htcomm : ∀ i j : Fin n, ft i * ft j = ft j * ft i)
    (hTtcomm : ∀ {j : Fin (n - 1)} {k : Fin n}, k ≠ strand j → k ≠ strandSucc j →
      fT j * ft k = ft k * fT j)
    (hTtsucc : ∀ j : Fin (n - 1),
      fT j * ft (strandSucc j) = ft (strand j) * fT j +
        (↑(hΔ.unit ^ 2)⁻¹ : R) •
          ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
            ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
              (Polynomial.aeval (ft (strand j)) (interpPoly u hΔ c₁) *
                Polynomial.aeval (ft (strandSucc j)) (interpPoly u hΔ c₂)))
    (hTtself : ∀ j : Fin (n - 1),
      fT j * ft (strand j) = ft (strandSucc j) * fT j -
        (↑(hΔ.unit ^ 2)⁻¹ : R) •
          ∑ c₁ : Fin r, ∑ c₂ ∈ Finset.Ioi c₁,
            ((u c₂ - u c₁) * ((q : R) - ↑q⁻¹)) •
              (Polynomial.aeval (ft (strand j)) (interpPoly u hΔ c₁) *
                Polynomial.aeval (ft (strandSucc j)) (interpPoly u hΔ c₂))) :
    ModifiedArikiKoikeAlgebra R q u hΔ n →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim ft fT), by
      intro x y hrel
      cases hrel with
      | quad i =>
        simpa [map_mul, map_sub, map_add] using hquad i
      | cyclotomic i =>
        rw [map_list_prod, map_zero, List.map_map]
        convert hcyc i using 2
        ext m
        simp
      | braid h =>
        simpa [map_mul] using hbraid h
      | T_comm h =>
        simpa [map_mul] using hTcomm h
      | t_comm i j =>
        simpa [map_mul] using htcomm i j
      | T_t_comm hk₁ hk₂ =>
        simpa [map_mul] using hTtcomm hk₁ hk₂
      | T_t_succ j =>
        simp only [map_mul, map_add, map_smul, map_sum, algHom_aeval,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hTtsucc j
      | T_t_self j =>
        simp only [map_mul, map_sub, map_smul, map_sum, algHom_aeval,
          FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        exact hTtself j⟩

@[simp]
theorem lift_t {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fT : Fin (n - 1) → A)
    (hquad hcyc hbraid hTcomm htcomm hTtcomm hTtsucc hTtself) (i : Fin n) :
    lift ft fT hquad hcyc hbraid hTcomm htcomm hTtcomm hTtsucc hTtself (t q u hΔ i) = ft i := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

@[simp]
theorem lift_T {A : Type*} [Ring A] [Algebra R A]
    (ft : Fin n → A) (fT : Fin (n - 1) → A)
    (hquad hcyc hbraid hTcomm htcomm hTtcomm hTtsucc hTtself) (j : Fin (n - 1)) :
    lift ft fT hquad hcyc hbraid hTcomm htcomm hTtcomm hTtsucc hTtself (T q u hΔ j) = fT j := by
  exact (RingQuot.liftAlgHom_mkAlgHom_apply (S := R) _ _ _).trans (by simp)

/-- Two $R$-algebra homomorphisms out of $\mathcal{H}_{n,r}$ agreeing on all $t_i$ and $T_j$ are
equal. -/
@[ext]
theorem hom_ext {A : Type*} [Ring A] [Algebra R A]
    {F G : ModifiedArikiKoikeAlgebra R q u hΔ n →ₐ[R] A}
    (ht : ∀ i : Fin n, F (t q u hΔ i) = G (t q u hΔ i))
    (hT : ∀ j : Fin (n - 1), F (T q u hΔ j) = G (T q u hΔ j)) :
    F = G := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext x
  cases x with
  | inl i => exact ht i
  | inr j => exact hT j

/-- The generators $\{t_1, \ldots, t_n\} \cup \{T_1, \ldots, T_{n-1}\}$ generate
$\mathcal{H}_{n,r}$ as an $R$-algebra. -/
theorem adjoin_t_union_T :
    Algebra.adjoin R
      (Set.range (t q u hΔ (n := n)) ∪ Set.range (T q u hΔ (n := n))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mkAlgHom_surjective (q := q) (u := u) (hΔ := hΔ) (n := n) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    cases g with
    | inl i =>
      exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    | inr j =>
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- Canonical $R$-algebra homomorphism from the type-$A$ Iwahori-Hecke algebra
$\mathcal{H}_n(R, q)$ into $\mathcal{H}_{n,r}$ sending $T_j \mapsto T_j$. -/
noncomputable def heckeHom (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    TauCeti.TypeAHeckeAlgebra R q n →ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  TauCeti.TypeAHeckeAlgebra.lift (q := q)
    (T q u hΔ)
    (fun i ↦ T_mul_self i)
    (fun h ↦ T_braid (Or.inl h))
    (fun h ↦ T_comm (Or.inl h))

@[simp]
theorem heckeHom_T (j : Fin (n - 1)) :
    heckeHom q u hΔ n (TauCeti.TypeAHeckeAlgebra.T q j) = T q u hΔ j := by
  simp [heckeHom]

/-- Canonical Iwahori-Hecke basis element $T_w \in \mathcal{H}_{n,r}$ for
$w \in \mathfrak{S}(n)$. -/
noncomputable def Tw (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) {n : ℕ}
    (w : Equiv.Perm (Fin n)) : ModifiedArikiKoikeAlgebra R q u hΔ n :=
  heckeHom q u hΔ n (TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem n) w)

theorem Tw_def (w : Equiv.Perm (Fin n)) :
    Tw q u hΔ w =
      heckeHom q u hΔ n (TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem n) w) := by
  rfl

@[simp]
theorem Tw_one :
    Tw q u hΔ (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [Tw_def]

@[simp]
theorem Tw_transposition (j : Fin (n - 1)) :
    Tw q u hΔ (transposition j) = T q u hΔ j := by
  rw [Tw_def, ← TauCeti.permCoxeterSystem_simple,
    TauCeti.TypeAHeckeAlgebra.Tw_simple (TauCeti.permCoxeterSystem n), heckeHom_T]

theorem Tw_wordProd {ω : List (Fin (n - 1))} (hω : (TauCeti.permCoxeterSystem n).IsReduced ω) :
    Tw q u hΔ ((TauCeti.permCoxeterSystem n).wordProd ω) = (ω.map (T q u hΔ)).prod := by
  rw [Tw_def, TauCeti.TypeAHeckeAlgebra.Tw_wordProd (TauCeti.permCoxeterSystem n) hω,
    map_list_prod, List.map_map]
  congr 2
  ext j
  exact heckeHom_T j

theorem Tw_mul_of_length_add {v w : Equiv.Perm (Fin n)}
    (h : (TauCeti.permCoxeterSystem n).length (v * w) =
      (TauCeti.permCoxeterSystem n).length v + (TauCeti.permCoxeterSystem n).length w) :
    Tw q u hΔ v * Tw q u hΔ w = Tw q u hΔ (v * w) := by
  rw [Tw_def, Tw_def, ← map_mul,
    TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (TauCeti.permCoxeterSystem n) h, Tw_def]

theorem T_mul_Tw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : ¬(TauCeti.permCoxeterSystem n).IsLeftDescent w j) :
    T q u hΔ j * Tw q u hΔ w = Tw q u hΔ (transposition j * w) := by
  rw [← heckeHom_T, Tw_def, ← map_mul,
    TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_not_isLeftDescent (TauCeti.permCoxeterSystem n) h,
    TauCeti.permCoxeterSystem_simple, Tw_def]

theorem T_mul_Tw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : (TauCeti.permCoxeterSystem n).IsLeftDescent w j) :
    T q u hΔ j * Tw q u hΔ w =
      ((q : R) - ↑q⁻¹) • Tw q u hΔ w + Tw q u hΔ (transposition j * w) := by
  rw [← heckeHom_T, Tw_def, ← map_mul,
    TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_isLeftDescent (TauCeti.permCoxeterSystem n) h,
    TauCeti.permCoxeterSystem_simple, map_add, map_smul]
  rfl

theorem Tw_mul_T_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : ¬(TauCeti.permCoxeterSystem n).IsRightDescent w j) :
    Tw q u hΔ w * T q u hΔ j = Tw q u hΔ (w * transposition j) := by
  rw [← heckeHom_T, Tw_def, ← map_mul,
    TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_not_isRightDescent (TauCeti.permCoxeterSystem n) h,
    TauCeti.permCoxeterSystem_simple, Tw_def]

theorem Tw_mul_T_of_isRightDescent {w : Equiv.Perm (Fin n)} {j : Fin (n - 1)}
    (h : (TauCeti.permCoxeterSystem n).IsRightDescent w j) :
    Tw q u hΔ w * T q u hΔ j =
      ((q : R) - ↑q⁻¹) • Tw q u hΔ w + Tw q u hΔ (w * transposition j) := by
  rw [← heckeHom_T, Tw_def, ← map_mul,
    TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_isRightDescent (TauCeti.permCoxeterSystem n) h,
    TauCeti.permCoxeterSystem_simple, map_add, map_smul]
  rfl

theorem isUnit_T (j : Fin (n - 1)) : IsUnit (T q u hΔ j) := by
  rw [← heckeHom_T]
  exact (TauCeti.TypeAHeckeAlgebra.isUnit_T j).map (heckeHom q u hΔ n)

theorem isUnit_Tw (w : Equiv.Perm (Fin n)) : IsUnit (Tw q u hΔ w) := by
  rw [Tw_def]
  exact (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (TauCeti.permCoxeterSystem n) w).map
    (heckeHom q u hΔ n)

/-- The commutative polynomial subalgebra $R[t_1, \ldots, t_n] \subseteq \mathcal{H}_{n,r}$
generated by $t_1, \ldots, t_n$. -/
def polySubalgebra (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    Subalgebra R (ModifiedArikiKoikeAlgebra R q u hΔ n) :=
  Algebra.adjoin R (Set.range (t q u hΔ (n := n)))

theorem polySubalgebra_def :
    polySubalgebra q u hΔ n = Algebra.adjoin R (Set.range (t q u hΔ (n := n))) := by
  rfl

theorem t_mem_polySubalgebra (i : Fin n) :
    t q u hΔ i ∈ polySubalgebra q u hΔ n :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem mul_comm_of_mem_polySubalgebra {x y : ModifiedArikiKoikeAlgebra R q u hΔ n}
    (hx : x ∈ polySubalgebra q u hΔ n) (hy : y ∈ polySubalgebra q u hΔ n) :
    x * y = y * x := by
  have ht : ∀ i : Fin n, Commute (t q u hΔ i) y := by
    intro i
    rw [polySubalgebra_def] at hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      exact t_comm i j
    | algebraMap c =>
      exact (Algebra.commutes c (t q u hΔ i)).symm
    | add a b _ _ iha ihb =>
      exact iha.add_right ihb
    | mul a b _ _ iha ihb =>
      exact iha.mul_right ihb
  rw [polySubalgebra_def] at hx
  refine Commute.eq ?_
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩
    exact ht i
  | algebraMap c =>
    exact Algebra.commutes c y
  | add a b _ _ iha ihb =>
    exact iha.add_left ihb
  | mul a b _ _ iha ihb =>
    exact iha.mul_left ihb

/-- Commutative ring instance on $R[t_1, \ldots, t_n]$. -/
noncomputable instance instCommRingPolySubalgebra :
    CommRing ↥(polySubalgebra q u hΔ n) :=
  { (polySubalgebra q u hΔ n).toRing with
    mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_polySubalgebra a.2 b.2) }

/-- Multivariate polynomial evaluation $R[X_1, \ldots, X_n] \to R[t_1, \ldots, t_n]$ sending
$X_i \mapsto t_i$. -/
noncomputable def polyEvalSubalgebraHom (q : Rˣ) (u : Fin r → R)
    (hΔ : IsUnit (vandermondeDet u)) (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] ↥(polySubalgebra q u hΔ n) :=
  MvPolynomial.aeval fun i ↦ ⟨t q u hΔ i, t_mem_polySubalgebra i⟩

theorem polyEvalSubalgebraHom_X (i : Fin n) :
    (polyEvalSubalgebraHom q u hΔ n (MvPolynomial.X i) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = t q u hΔ i := by
  simp [polyEvalSubalgebraHom]

/-- Multivariate polynomial evaluation $R[X_1, \ldots, X_n] \to \mathcal{H}_{n,r}$ sending
$X_i \mapsto t_i$. -/
noncomputable def polyEvalHom (q : Rˣ) (u : Fin r → R) (hΔ : IsUnit (vandermondeDet u))
    (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] ModifiedArikiKoikeAlgebra R q u hΔ n :=
  (polySubalgebra q u hΔ n).val.comp (polyEvalSubalgebraHom q u hΔ n)

@[simp]
theorem polyEvalHom_X (i : Fin n) :
    polyEvalHom q u hΔ n (MvPolynomial.X i) = t q u hΔ i := by
  simp [polyEvalHom, polyEvalSubalgebraHom_X]

theorem polyEvalHom_C (c : R) :
    polyEvalHom q u hΔ n (MvPolynomial.C c) = algebraMap R _ c := by
  simp [polyEvalHom, polyEvalSubalgebraHom]

theorem polyEvalHom_mem_polySubalgebra (f : MvPolynomial (Fin n) R) :
    polyEvalHom q u hΔ n f ∈ polySubalgebra q u hΔ n :=
  (polyEvalSubalgebraHom q u hΔ n f).2

theorem range_polyEvalHom :
    (polyEvalHom q u hΔ n).range = polySubalgebra q u hΔ n := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact polyEvalHom_mem_polySubalgebra f
  · rw [polySubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, polyEvalHom_X i⟩

theorem polyEvalSubalgebraHom_surjective :
    Function.Surjective (polyEvalSubalgebraHom q u hΔ n) := by
  intro ⟨x, hx⟩
  rw [← range_polyEvalHom] at hx
  rcases hx with ⟨f, rfl⟩
  exact ⟨f, rfl⟩

@[simp]
theorem coe_polyEvalSubalgebraHom (f : MvPolynomial (Fin n) R) :
    ((polyEvalSubalgebraHom q u hΔ n f : ↥(polySubalgebra q u hΔ n)) :
      ModifiedArikiKoikeAlgebra R q u hΔ n) = polyEvalHom q u hΔ n f := by
  rfl

theorem aeval_t_mem_polySubalgebra (i : Fin n) (P : R[X]) :
    Polynomial.aeval (t q u hΔ i) P ∈ polySubalgebra q u hΔ n := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact add_mem hp₁ hp₂
  | monomial m c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem (t_mem_polySubalgebra i) m)

theorem B_mem_polySubalgebra (j : Fin (n - 1)) :
    B q u hΔ j ∈ polySubalgebra q u hΔ n := by
  rw [B_def]
  refine neg_mem (Subalgebra.smul_mem _ ?_ _)
  refine sum_mem fun c₁ _ ↦ sum_mem fun c₂ _ ↦ Subalgebra.smul_mem _ ?_ _
  exact mul_mem (aeval_t_mem_polySubalgebra _ _) (aeval_t_mem_polySubalgebra _ _)

end BasicAPI

end AlgebraDefinition

end Papers.arxiv_2308_10387
