module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Ilia Ilmer, Alexey
   Ovchinnikov, Vladimir Shpilrain, "BASS: Boolean Automorphisms Signature Scheme",
   arXiv:2306.11303 (v2), https://arxiv.org/abs/2306.11303v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2306_11303.Automorphisms

/-!
# The BASS Digital Signature Scheme: Signing, Verification, and Hash-to-Polynomial Conversion

Formalization of Section 2, Section 2.1, and Section 3.3 of `arXiv:2306.11303v2` on the canonical
shared carriers `Fin n → Bool`, `boolToRing ℤ`, `evalBool ℤ`, `BooleanFunction.boolCubeEquivFin`,
and `autBooleanizationEquivPerm`.

## Main declarations

- `embedPoly`, `embedBooleanization`, `liftAutToSucc`: $n$-to-$(n+1)$ embeddings and lifting.
- `extendAut`, `extendAut_ne_of_toBooleanization_ne`: Signing Step 2 extension $\tilde{\varphi}_r$
  and Remark 2 distinctness for distinct $r_1, r_2 \in \mathbb{G}_n$.
- `signPolynomial`, `IsVerifierCombiner`, `exists_isVerifierCombiner_of_coeffs`, `verifierR`,
  `verifierS`, `verifierS_eq_extendAut_verifierR`: signing, combiners, and $S=\tilde{\varphi}_r(R)$.
- `positiveProportion`, `deterministicVerify`, `deterministicVerify_valid_signature`: exact
  Boolean-cube positive proportions (in $[0, 1]$) and deterministic verification correctness.
- `monteCarloPositiveCount`, `monteCarloPositiveProportion`, `monteCarloVerify`,
  `monteCarloPositiveProportion_verifierS_eq_permuted`,
  `monteCarloVerify_of_valid_signature_same_orbit`, `monteCarloPositiveProportion_exhaustive`:
  Section 2.1 Monte Carlo estimation, bounds, orbit invariance, and exhaustive agreement.
- `hashToPolynomial`, `hashToBooleanization`, `hashVarIndex_injective_in_block`,
  `card_preimage_hashVarIndex`, `isSquareFreeMonomial_of_mem_support_hashToPolynomial`,
  `totalDegree_hashToPolynomial_le`: Section 3.3 deterministic 256-bit hash conversion.

## Source correspondence

- Section 2 (`\label{description}`, lines 89–158): `extendAut`,
  `extendAut_ne_of_toBooleanization_ne`, `signPolynomial`, `IsVerifierCombiner`,
  `exists_isVerifierCombiner_of_coeffs`, `verifierR`, `verifierS`,
  `verifierS_eq_extendAut_verifierR`, `positiveProportion`, `deterministicVerify`,
  `deterministicVerify_valid_signature`.
- Section 2.1 (lines 161–166): `monteCarloPositiveCount`, `monteCarloPositiveProportion`,
  `monteCarloVerify`, `monteCarloPositiveProportion_equiv_sample`,
  `monteCarloPositiveProportion_verifierS_eq_permuted`,
  `monteCarloVerify_of_valid_signature_same_orbit`, `monteCarloPositiveProportion_exhaustive`.
- Section 3.3 (`\label{hash}`, lines 220–240): `hashCoeffBit`, `hashVarBit`, `hashVarIndex`,
  `hashVarIndex_injective_in_block`, `card_preimage_hashVarIndex`, `hashBlockMonomial`,
  `hashBlockMonomial_eq_squareFreeMonomialOfFinset`,
  `isSquareFreeMonomial_of_mem_support_hashBlockMonomial`, `hashCoeffBitSum`, `hashBlockCoeff`,
  `hashBlockCoeff_mem`, `hashToPolynomial`, `hashToBooleanization`,
  `isSquareFreeMonomial_of_mem_support_hashToPolynomial`, `totalDegree_hashBlockMonomial_le`,
  `totalDegree_hashToPolynomial_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_11303

open MvPolynomial
open MvPolynomial.BooleanPolynomialRing
open PaperLib.MvPolynomial.BooleanPolynomialRing

/-! ### Extending Automorphisms from $n$ Variables to $n + 1$ Variables -/

/-- Projection of a Boolean $(n+1)$-tuple onto its first $n$ coordinates. -/
def restrictBoolTuple {n : ℕ} (b : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ b (Fin.castSucc i)
theorem restrictBoolTuple_def {n : ℕ} (b : Fin (n + 1) → Bool) :
    restrictBoolTuple b = fun i ↦ b (Fin.castSucc i) := by rfl
@[simp] theorem restrictBoolTuple_apply {n : ℕ} (b : Fin (n + 1) → Bool) (i : Fin n) :
    restrictBoolTuple b i = b (Fin.castSucc i) := by rfl

/-- Appending a Boolean bit `c` as the $(n+1)$-st coordinate of a Boolean $n$-tuple `b`. -/
def snocBoolTuple {n : ℕ} (b : Fin n → Bool) (c : Bool) : Fin (n + 1) → Bool := Fin.snoc b c
theorem snocBoolTuple_def {n : ℕ} (b : Fin n → Bool) (c : Bool) :
    snocBoolTuple b c = Fin.snoc b c := by rfl

@[simp] theorem restrictBoolTuple_snocBoolTuple {n : ℕ} (b : Fin n → Bool) (c : Bool) :
    restrictBoolTuple (snocBoolTuple b c) = b := by ext i; simp [snocBoolTuple_def]
@[simp] theorem snocBoolTuple_last {n : ℕ} (b : Fin n → Bool) (c : Bool) :
    snocBoolTuple b c (Fin.last n) = c := by simp [snocBoolTuple_def]
@[simp] theorem snocBoolTuple_castSucc {n : ℕ} (b : Fin n → Bool) (c : Bool) (i : Fin n) :
    snocBoolTuple b c (Fin.castSucc i) = b i := by simp [snocBoolTuple_def]
@[simp] theorem snocBoolTuple_restrictBoolTuple_last {n : ℕ} (b : Fin (n + 1) → Bool) :
    snocBoolTuple (restrictBoolTuple b) (b (Fin.last n)) = b := by
  ext i; induction i using Fin.lastCases with | last => simp | cast j => simp

/-- Canonical polynomial ring embedding $\mathbb{Z}[x_1, \ldots, x_n] \to_{+\ast}
\mathbb{Z}[x_1, \ldots, x_{n+1}]$ along `Fin.castSucc`. -/
noncomputable def embedPoly {n : ℕ} : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin (n + 1)) ℤ :=
  (rename Fin.castSucc).toRingHom
theorem embedPoly_def {n : ℕ} :
    (embedPoly : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin (n + 1)) ℤ) =
      (rename Fin.castSucc).toRingHom := by rfl

@[simp] theorem embedPoly_X {n : ℕ} (i : Fin n) :
    embedPoly (X i : MvPolynomial (Fin n) ℤ) = X (Fin.castSucc i) := rename_X Fin.castSucc i
theorem embedPoly_C {n : ℕ} (a : ℤ) :
    embedPoly (C a : MvPolynomial (Fin n) ℤ) = C a := rename_C Fin.castSucc a

@[simp] theorem eval_embedPoly {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (b : Fin (n + 1) → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) (embedPoly P) =
      MvPolynomial.eval (boolToRing ℤ (restrictBoolTuple b)) P := by
  rw [embedPoly_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ by simp [boolToRing_apply])

/-- For any $P \in \mathbb{Z}[x_1, \ldots, x_n]$, `embedPoly P` does not depend on $x_{n+1}$. -/
theorem last_notMem_vars_embedPoly {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    Fin.last n ∉ (embedPoly P).vars := by
  intro hmem
  rcases Finset.mem_image.mp (vars_rename Fin.castSucc P hmem) with ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

/-- The embedding `embedPoly` maps $\mathbb{G}_n$ into $\mathbb{G}_{n+1}$. -/
theorem embedPoly_mem_GSet {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ GSet n) :
    embedPoly P ∈ GSet (n + 1) := by
  rw [mem_GSet_iff] at hP ⊢
  induction hP with
  | var i => rw [embedPoly_X]; exact InGSet.var (Fin.castSucc i)
  | one_sub _ ih => rw [map_sub, map_one]; exact InGSet.one_sub ih
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact InGSet.mul ih₁ ih₂

/-- The embedding `embedPoly` maps the Booleanization ideal $I_n$ into $I_{n+1}$. -/
theorem embedPoly_mem_booleanIdeal {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P ∈ booleanIdeal n) : embedPoly P ∈ booleanIdeal (n + 1) := by
  rw [mem_fieldEqIdeal_iff_eval_bool_eq_zero] at hP ⊢
  intro b; rw [eval_embedPoly]; exact hP (restrictBoolTuple b)

/-- Canonical ring homomorphism $B(\mathbb{Z}[x_1, \ldots, x_n]) \to_{+\ast}
B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$. -/
noncomputable def embedBooleanization {n : ℕ} : Booleanization n →+* Booleanization (n + 1) :=
  Ideal.Quotient.lift (booleanIdeal n) (toBooleanization.comp embedPoly)
    (fun _ hP ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (embedPoly_mem_booleanIdeal hP))

@[simp] theorem embedBooleanization_toBooleanization {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    embedBooleanization (toBooleanization P) = toBooleanization (embedPoly P) := by rfl

@[simp] theorem evalBool_embedBooleanization {n : ℕ} (p : Booleanization n)
    (b : Fin (n + 1) → Bool) :
    evalBool ℤ b (embedBooleanization p) = evalBool ℤ (restrictBoolTuple b) p := by
  rcases mk_surjective ℤ n p with ⟨P, rfl⟩; simp [evalBool_mk]

/-- Lifting a permutation of `Fin n → Bool` to `Fin (n + 1) → Bool` by acting on the first $n$
coordinates and fixing the $(n+1)$-st coordinate. -/
def liftPermToSucc {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    Equiv.Perm (Fin (n + 1) → Bool) where
  toFun b := snocBoolTuple (σ (restrictBoolTuple b)) (b (Fin.last n))
  invFun b := snocBoolTuple (σ.symm (restrictBoolTuple b)) (b (Fin.last n))
  left_inv b := by simp
  right_inv b := by simp

theorem liftPermToSucc_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (b : Fin (n + 1) → Bool) :
    liftPermToSucc σ b = snocBoolTuple (σ (restrictBoolTuple b)) (b (Fin.last n)) := by rfl
theorem liftPermToSucc_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (b : Fin (n + 1) → Bool) :
    (liftPermToSucc σ).symm b =
      snocBoolTuple (σ.symm (restrictBoolTuple b)) (b (Fin.last n)) := by rfl

@[simp] theorem restrictBoolTuple_liftPermToSucc_symm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (b : Fin (n + 1) → Bool) :
    restrictBoolTuple ((liftPermToSucc σ).symm b) = σ.symm (restrictBoolTuple b) := by
  simp [liftPermToSucc_symm_apply]
@[simp] theorem liftPermToSucc_symm_last {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (b : Fin (n + 1) → Bool) : (liftPermToSucc σ).symm b (Fin.last n) = b (Fin.last n) := by
  simp [liftPermToSucc_symm_apply]

/-- Lifting $\varphi \in \mathrm{RingAut}(B(\mathbb{Z}[x_1, \ldots, x_n]))$ to
$B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$ by acting as $\varphi$ on $x_1, \ldots, x_n$ and fixing
$x_{n+1}$. -/
noncomputable def liftAutToSucc {n : ℕ} (φ : RingAut (Booleanization n)) :
    RingAut (Booleanization (n + 1)) :=
  (autBooleanizationEquivPerm (n + 1)).symm (liftPermToSucc (autBooleanizationEquivPerm n φ))
theorem liftAutToSucc_def {n : ℕ} (φ : RingAut (Booleanization n)) :
    liftAutToSucc φ =
      (autBooleanizationEquivPerm (n + 1)).symm
        (liftPermToSucc (autBooleanizationEquivPerm n φ)) := by rfl

@[simp] theorem liftAutToSucc_embedBooleanization {n : ℕ} (φ : RingAut (Booleanization n))
    (p : Booleanization n) :
    liftAutToSucc φ (embedBooleanization p) = embedBooleanization (φ p) := by
  apply ext_evalBool ℤ; intro b
  rw [liftAutToSucc_def, evalBool_ringAutIntEquivPerm_symm, evalBool_embedBooleanization,
    evalBool_embedBooleanization, restrictBoolTuple_liftPermToSucc_symm, evalBool_ringAutInt]

@[simp] theorem liftAutToSucc_X_last {n : ℕ} (φ : RingAut (Booleanization n)) :
    liftAutToSucc φ (toBooleanization (X (Fin.last n))) =
      toBooleanization (X (Fin.last n)) := by
  apply ext_evalBool ℤ; intro b
  rw [liftAutToSucc_def, evalBool_ringAutIntEquivPerm_symm, evalBool_mk, evalBool_mk,
    eval_X, eval_X, boolToRing_apply, boolToRing_apply, liftPermToSucc_symm_last]

/-- The elementary automorphism $\alpha_{n+1, r}$ fixes every embedded $n$-variable element. -/
@[simp] theorem elementaryAut_last_embedBooleanization {n : ℕ} (r : MvPolynomial (Fin n) ℤ)
    (hr : r ∈ GSet n) (p : Booleanization n) :
    elementaryAut (Fin.last n) (embedPoly r) (embedPoly_mem_GSet hr)
      (last_notMem_vars_embedPoly r) (embedBooleanization p) = embedBooleanization p := by
  rcases mk_surjective ℤ n p with ⟨P, rfl⟩
  rw [embedBooleanization_toBooleanization, elementaryAut_toBooleanization,
    elementaryEnd_eq_self_of_notMem_vars (Fin.last n) (embedPoly r)
      (last_notMem_vars_embedPoly P)]

/-- Extension of $\varphi \in \mathrm{Aut}(B(\mathbb{Z}[x_1, \ldots, x_n]))$ to
$B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$ using $r \in \mathbb{G}_n$, sending $x_i \mapsto \varphi(x_i)$
($1 \le i \le n$) and $x_{n+1} \mapsto x_{n+1} + r - 2 x_{n+1} \cdot r$. -/
noncomputable def extendAut {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n) : RingAut (Booleanization (n + 1)) :=
  (elementaryAut (Fin.last n) (embedPoly r) (embedPoly_mem_GSet hr)
    (last_notMem_vars_embedPoly r)) * (liftAutToSucc φ)
theorem extendAut_def {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n) :
    extendAut φ r hr =
      (elementaryAut (Fin.last n) (embedPoly r) (embedPoly_mem_GSet hr)
        (last_notMem_vars_embedPoly r)) * (liftAutToSucc φ) := by rfl

/-- The extended automorphism $\tilde{\varphi}_r$ restricts to $\varphi$ on $n$-variable
elements. -/
@[simp] theorem extendAut_embedBooleanization {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n) (p : Booleanization n) :
    extendAut φ r hr (embedBooleanization p) = embedBooleanization (φ p) := by
  rw [extendAut_def]
  change elementaryAut (Fin.last n) (embedPoly r) (embedPoly_mem_GSet hr)
    (last_notMem_vars_embedPoly r) (liftAutToSucc φ (embedBooleanization p)) = _
  rw [liftAutToSucc_embedBooleanization, elementaryAut_last_embedBooleanization r hr (φ p)]

/-- The extended automorphism $\tilde{\varphi}_r$ maps $x_{n+1}$ to
$x_{n+1} + r(x_1, \ldots, x_n) - 2 x_{n+1} \cdot r(x_1, \ldots, x_n)$. -/
@[simp] theorem extendAut_X_last {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n) :
    extendAut φ r hr (toBooleanization (X (Fin.last n))) =
      toBooleanization (X (Fin.last n) + embedPoly r - 2 * X (Fin.last n) * embedPoly r) := by
  rw [extendAut_def]
  change elementaryAut (Fin.last n) (embedPoly r) (embedPoly_mem_GSet hr)
    (last_notMem_vars_embedPoly r) (liftAutToSucc φ (toBooleanization (X (Fin.last n)))) = _
  rw [liftAutToSucc_X_last, elementaryAut_toBooleanization, elementaryEnd_X_self]

/-- Distinct Boolean functions $r_1, r_2 \in \mathbb{G}_n$ in $B(\mathbb{Z}[x_1, \ldots, x_n])$
yield distinct extended automorphisms $\tilde{\varphi}_{r_1} \ne \tilde{\varphi}_{r_2}$. -/
theorem extendAut_ne_of_toBooleanization_ne {n : ℕ} (φ : RingAut (Booleanization n))
    {r₁ r₂ : MvPolynomial (Fin n) ℤ} (hr₁ : r₁ ∈ GSet n) (hr₂ : r₂ ∈ GSet n)
    (hne : toBooleanization r₁ ≠ toBooleanization r₂) :
    extendAut φ r₁ hr₁ ≠ extendAut φ r₂ hr₂ := by
  intro heq; apply hne; apply ext_evalBool ℤ; intro b
  let b0 : Fin (n + 1) → Bool := snocBoolTuple b false
  have hlast : extendAut φ r₁ hr₁ (toBooleanization (X (Fin.last n))) =
      extendAut φ r₂ hr₂ (toBooleanization (X (Fin.last n))) := by rw [heq]
  have hev := congrArg (fun p ↦ evalBool ℤ b0 p) hlast
  simpa [b0, extendAut_X_last, evalBool_mk, boolToRing_apply] using hev

/-! ### Signing, Verification, Combiner Polynomials, and Correctness of BASS -/

/-- Signature $\tilde{\varphi}_r(Q) \in B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$ on message
polynomial $Q$. -/
noncomputable def signPolynomial {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (Q : Booleanization (n + 1)) : Booleanization (n + 1) := extendAut φ r hr Q
theorem signPolynomial_def {n : ℕ} (φ : RingAut (Booleanization n))
    (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n) (Q : Booleanization (n + 1)) :
    signPolynomial φ r hr Q = extendAut φ r hr Q := by rfl

/-- A 4-variable polynomial $u \in \mathbb{Z}[x, y, z, t]$ is a valid verifier combiner polynomial
if all its monomials are square-free (canonical representative in $B(\mathbb{Z}[x, y, z, t])$) and
all its coefficients lie in $\{0, 1, -1, 2, -2\}$. -/
def IsVerifierCombiner (u : MvPolynomial (Fin 4) ℤ) : Prop :=
  (∀ m ∈ u.support, IsSquareFreeMonomial m) ∧
    (∀ m : Fin 4 →₀ ℕ, u.coeff m ∈ ({-2, -1, 0, 1, 2} : Set ℤ))
theorem isVerifierCombiner_def (u : MvPolynomial (Fin 4) ℤ) :
    IsVerifierCombiner u ↔
      (∀ m ∈ u.support, IsSquareFreeMonomial m) ∧
        (∀ m : Fin 4 →₀ ℕ, u.coeff m ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) := by rfl

/-- The zero polynomial is a valid verifier combiner polynomial. -/
theorem isVerifierCombiner_zero : IsVerifierCombiner 0 := by
  rw [isVerifierCombiner_def]; exact ⟨fun _ hm ↦ by simp at hm, fun _ ↦ by simp⟩

/-- Negating a valid verifier combiner polynomial preserves `IsVerifierCombiner`. -/
theorem isVerifierCombiner_neg {u : MvPolynomial (Fin 4) ℤ} (hu : IsVerifierCombiner u) :
    IsVerifierCombiner (-u) := by
  rw [isVerifierCombiner_def] at hu ⊢
  refine ⟨fun m hm ↦ hu.1 m (by simpa [mem_support_iff] using hm), fun m ↦ ?_⟩
  have h := hu.2 m; rw [coeff_neg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with h | h | h | h | h <;> simp [h]

/-- Every valid verifier combiner polynomial in $\mathbb{Z}[x, y, z, t]$ has total degree at
most $4$. -/
theorem totalDegree_le_of_isVerifierCombiner {u : MvPolynomial (Fin 4) ℤ}
    (hu : IsVerifierCombiner u) : u.totalDegree ≤ 4 := by
  rw [isVerifierCombiner_def] at hu; rw [totalDegree]
  exact Finset.sup_le (fun m hm ↦ by
    rw [← monomialDegree_def]; exact monomialDegree_le_of_isSquareFreeMonomial (hu.1 m hm))

private theorem sum_single_one_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ s, Finsupp.single j (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hia : a = i
    · subst hia; simp [hat]
    · simp [hia, Ne.symm hia]

private theorem sum_single_one_injective {n : ℕ} :
    Function.Injective (fun s : Finset (Fin n) ↦ ∑ j ∈ s, Finsupp.single j (1 : ℕ)) := by
  intro s₁ s₂ h; ext i
  have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
  rw [sum_single_one_apply, sum_single_one_apply] at hi
  by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> simp [h₁, h₂] at hi ⊢

private theorem isSquareFreeMonomial_sum_single_one {n : ℕ} (s : Finset (Fin n)) :
    IsSquareFreeMonomial (∑ j ∈ s, Finsupp.single j (1 : ℕ)) := by
  rw [isSquareFreeMonomial_def]; intro i; rw [sum_single_one_apply]; split_ifs <;> decide

private theorem squareFreeMonomialOfFinset_eq_monomial {n : ℕ} (s : Finset (Fin n)) :
    squareFreeMonomialOfFinset s = monomial (∑ j ∈ s, Finsupp.single j (1 : ℕ)) (1 : ℤ) := by
  classical
  rw [squareFreeMonomialOfFinset_def]
  induction s using Finset.induction with
  | empty => simp [monomial_zero']
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, X, monomial_mul_monomial, one_mul]

private theorem coeff_sum_squareFree (c : Finset (Fin 4) → ℤ) (m : Fin 4 →₀ ℕ) :
    (∑ s : Finset (Fin 4), C (c s) * squareFreeMonomialOfFinset s).coeff m =
      ∑ s : Finset (Fin 4), if (∑ i ∈ s, Finsupp.single i (1 : ℕ)) = m then c s else 0 := by
  rw [coeff_sum]; refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [squareFreeMonomialOfFinset_eq_monomial, coeff_C_mul, coeff_monomial]; split_ifs <;> simp

private theorem sum_ite_eq_single_one (c : Finset (Fin 4) → ℤ) (s : Finset (Fin 4)) :
    (∑ t : Finset (Fin 4),
      if (∑ i ∈ t, Finsupp.single i (1 : ℕ)) = ∑ i ∈ s, Finsupp.single i 1
      then c t else 0) = c s := by
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    exact ite_eq_right_iff.mpr (fun heq ↦ absurd (sum_single_one_injective heq) hts)
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Every coefficient assignment $c : \mathrm{Finset}(\mathrm{Fin}\ 4) \to \{-2, -1, 0, 1, 2\}$ on
the square-free basis of $B(\mathbb{Z}[x, y, z, t])$ is realized by a valid verifier combiner. -/
theorem exists_isVerifierCombiner_of_coeffs (c : Finset (Fin 4) → ℤ)
    (hc : ∀ s : Finset (Fin 4), c s ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) :
    ∃ u : MvPolynomial (Fin 4) ℤ, IsVerifierCombiner u ∧
      ∀ s : Finset (Fin 4), u.coeff (∑ i ∈ s, Finsupp.single i 1) = c s := by
  classical
  refine ⟨∑ s : Finset (Fin 4), C (c s) * squareFreeMonomialOfFinset s, ?_,
    fun s ↦ by rw [coeff_sum_squareFree, sum_ite_eq_single_one]⟩
  rw [isVerifierCombiner_def]
  refine ⟨fun m hm ↦ ?_, fun m ↦ ?_⟩
  · rw [mem_support_iff, coeff_sum_squareFree] at hm
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hsm : (∑ i ∈ s, Finsupp.single i (1 : ℕ)) = m := by by_contra hne; simp [hne] at hs
    rw [← hsm]; exact isSquareFreeMonomial_sum_single_one s
  · rw [coeff_sum_squareFree]
    by_cases hex : ∃ s : Finset (Fin 4), (∑ i ∈ s, Finsupp.single i (1 : ℕ)) = m
    · rcases hex with ⟨s, rfl⟩; rw [sum_ite_eq_single_one]; exact hc s
    · push Not at hex; rw [Finset.sum_eq_zero (fun t _ ↦ by simp [hex t])]; simp

/-- Verifier polynomial $R = u(P_1, P_2, P_3, Q) \in B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$. -/
noncomputable def verifierR {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) : Booleanization (n + 1) :=
  aeval ![embedBooleanization P₁, embedBooleanization P₂, embedBooleanization P₃, Q] u
theorem verifierR_def {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    verifierR u P₁ P₂ P₃ Q =
      aeval ![embedBooleanization P₁, embedBooleanization P₂, embedBooleanization P₃, Q] u := by
  rfl

/-- Verifier polynomial $S = u(Y_1, Y_2, Y_3, \mathrm{sig}) \in
B(\mathbb{Z}[x_1, \ldots, x_{n+1}])$. -/
noncomputable def verifierS {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (Y₁ Y₂ Y₃ : Booleanization n) (sig : Booleanization (n + 1)) : Booleanization (n + 1) :=
  aeval ![embedBooleanization Y₁, embedBooleanization Y₂, embedBooleanization Y₃, sig] u
theorem verifierS_def {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (Y₁ Y₂ Y₃ : Booleanization n) (sig : Booleanization (n + 1)) :
    verifierS u Y₁ Y₂ Y₃ sig =
      aeval ![embedBooleanization Y₁, embedBooleanization Y₂, embedBooleanization Y₃, sig] u := by
  rfl

/-- For any combiner $u$ and valid signature $\mathrm{sig} = \tilde{\varphi}_r(Q)$,
$S = u(\varphi(P_1), \varphi(P_2), \varphi(P_3), \tilde{\varphi}_r(Q)) = \tilde{\varphi}_r(R)$. -/
theorem verifierS_eq_extendAut_verifierR {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q) =
      extendAut φ r hr (verifierR u P₁ P₂ P₃ Q) := by
  rw [verifierS_def, verifierR_def, signPolynomial_def]
  induction u using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X u₁ idx ih => simp only [map_mul, aeval_X, ih]; congr 1; fin_cases idx <;> simp

/-- For a valid signature, $S$ and $R$ have identical positive-value counts. -/
@[simp] theorem quotientPositiveCount_verifierS {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    quotientPositiveCount (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) =
      quotientPositiveCount (verifierR u P₁ P₂ P₃ Q) := by
  rw [verifierS_eq_extendAut_verifierR, quotientPositiveCount_aut]

/-- For a valid signature, $S$ and $R$ have identical zero counts. -/
@[simp] theorem quotientZeroCount_verifierS {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    quotientZeroCount (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) =
      quotientZeroCount (verifierR u P₁ P₂ P₃ Q) := by
  rw [verifierS_eq_extendAut_verifierR, quotientZeroCount_aut]

/-- Exact deterministic proportion of positive values of $p \in B(K)$ on the $2^m$ Boolean
$m$-tuples. -/
noncomputable def positiveProportion {m : ℕ} (p : Booleanization m) : ℚ :=
  (quotientPositiveCount p : ℚ) / (2 ^ m : ℚ)
theorem positiveProportion_def {m : ℕ} (p : Booleanization m) :
    positiveProportion p = (quotientPositiveCount p : ℚ) / (2 ^ m : ℚ) := by rfl

/-- The exact proportion of positive values on the Boolean cube is nonnegative. -/
theorem positiveProportion_nonneg {m : ℕ} (p : Booleanization m) : 0 ≤ positiveProportion p := by
  rw [positiveProportion_def]; positivity

/-- The exact proportion of positive values on the Boolean cube is at most $1$. -/
theorem positiveProportion_le_one {m : ℕ} (p : Booleanization m) : positiveProportion p ≤ 1 := by
  rw [positiveProportion_def, div_le_one (by positivity), quotientPositiveCount_def,
    quotientPositiveBooleanTuples_def]
  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

@[simp] theorem positiveProportion_aut {m : ℕ} (φ : RingAut (Booleanization m))
    (p : Booleanization m) : positiveProportion (φ p) = positiveProportion p := by
  simp [positiveProportion_def]

/-- For a valid signature, $S$ and $R$ have identical deterministic positive proportions. -/
@[simp] theorem positiveProportion_verifierS {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    positiveProportion (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) =
      positiveProportion (verifierR u P₁ P₂ P₃ Q) := by
  rw [verifierS_eq_extendAut_verifierR, positiveProportion_aut]

/-- Deterministic verification: accept iff positive proportions of $R, S$ differ by $\le 3\%$. -/
def deterministicVerify {m : ℕ} (R S : Booleanization m) : Prop :=
  |positiveProportion R - positiveProportion S| ≤ 3 / 100
theorem deterministicVerify_def {m : ℕ} (R S : Booleanization m) :
    deterministicVerify R S ↔ |positiveProportion R - positiveProportion S| ≤ 3 / 100 := by rfl

/-- Every valid signature is accepted by deterministic verification for every combiner $u$. -/
theorem deterministicVerify_valid_signature {n : ℕ} (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    deterministicVerify (verifierR u P₁ P₂ P₃ Q)
      (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) := by
  rw [deterministicVerify_def, positiveProportion_verifierS, sub_self, abs_zero]; norm_num

/-! ### Monte Carlo Method for Counting Positive Values on Boolean Tuples -/

/-- Number of trials in `sample : Fin N → Fin m → Bool` where $p \in B(K)$ is positive. -/
noncomputable def monteCarloPositiveCount {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) : ℕ :=
  (Finset.univ.filter (fun j : Fin N ↦ 0 < evalBool ℤ (sample j) p)).card
theorem monteCarloPositiveCount_def {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) :
    monteCarloPositiveCount sample p =
      (Finset.univ.filter (fun j : Fin N ↦ 0 < evalBool ℤ (sample j) p)).card := by rfl

/-- Monte Carlo estimated proportion of positive values of $p \in B(K)$ over $N$ trials. -/
noncomputable def monteCarloPositiveProportion {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) : ℚ := (monteCarloPositiveCount sample p : ℚ) / (N : ℚ)
theorem monteCarloPositiveProportion_def {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) :
    monteCarloPositiveProportion sample p =
      (monteCarloPositiveCount sample p : ℚ) / (N : ℚ) := by rfl

/-- The Monte Carlo estimated proportion of positive values is nonnegative. -/
theorem monteCarloPositiveProportion_nonneg {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) : 0 ≤ monteCarloPositiveProportion sample p := by
  rw [monteCarloPositiveProportion_def]; positivity

/-- The Monte Carlo estimated proportion of positive values is at most $1$. -/
theorem monteCarloPositiveProportion_le_one {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (p : Booleanization m) : monteCarloPositiveProportion sample p ≤ 1 := by
  rw [monteCarloPositiveProportion_def]
  by_cases hN : N = 0
  · subst hN; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)), monteCarloPositiveCount_def]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

/-- Monte Carlo verification: accept iff estimated proportions of $R, S$ differ by $\le 3\%$. -/
def monteCarloVerify {m N : ℕ} (sample : Fin N → Fin m → Bool) (R S : Booleanization m) : Prop :=
  |monteCarloPositiveProportion sample R - monteCarloPositiveProportion sample S| ≤ 3 / 100
theorem monteCarloVerify_def {m N : ℕ} (sample : Fin N → Fin m → Bool) (R S : Booleanization m) :
    monteCarloVerify sample R S ↔
      |monteCarloPositiveProportion sample R - monteCarloPositiveProportion sample S| ≤
        3 / 100 := by rfl

/-- Evaluating $\varphi(p)$ on `sample` gives the same Monte Carlo positive count as evaluating
$p$ on `(autBooleanizationEquivPerm m φ).symm ∘ sample`. -/
@[simp] theorem monteCarloPositiveCount_aut {m N : ℕ} (sample : Fin N → Fin m → Bool)
    (φ : RingAut (Booleanization m)) (p : Booleanization m) :
    monteCarloPositiveCount sample (φ p) =
      monteCarloPositiveCount (fun j ↦ (autBooleanizationEquivPerm m φ).symm (sample j)) p := by
  simp only [monteCarloPositiveCount_def, evalBool_ringAutInt]

/-- Evaluating $\varphi(p)$ on `sample` gives the same Monte Carlo proportion as evaluating $p$
on `(autBooleanizationEquivPerm m φ).symm ∘ sample`. -/
@[simp] theorem monteCarloPositiveProportion_equiv_sample {m N : ℕ}
    (sample : Fin N → Fin m → Bool) (φ : RingAut (Booleanization m)) (p : Booleanization m) :
    monteCarloPositiveProportion sample (φ p) =
      monteCarloPositiveProportion
        (fun j ↦ (autBooleanizationEquivPerm m φ).symm (sample j)) p := by
  simp [monteCarloPositiveProportion_def]

/-- For a valid signature, evaluating $S$ on `sample` yields the exact same Monte Carlo proportion
as evaluating $R$ on `(autBooleanizationEquivPerm (n + 1) (extendAut φ r hr)).symm ∘ sample`. -/
theorem monteCarloPositiveProportion_verifierS_eq_permuted {n N : ℕ}
    (sample : Fin N → Fin (n + 1) → Bool) (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) :
    monteCarloPositiveProportion sample
        (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) =
      monteCarloPositiveProportion
        (fun j ↦ (autBooleanizationEquivPerm (n + 1) (extendAut φ r hr)).symm (sample j))
        (verifierR u P₁ P₂ P₃ Q) := by
  rw [verifierS_eq_extendAut_verifierR, monteCarloPositiveProportion_equiv_sample]

/-- If the sample is closed up to trial permutation under the extended automorphism's action on
`Fin (n + 1) → Bool`, then the Monte Carlo estimates for $R$ and $S$ coincide and every valid
signature passes `monteCarloVerify`. -/
theorem monteCarloVerify_of_valid_signature_same_orbit {n N : ℕ}
    (sample : Fin N → Fin (n + 1) → Bool) (u : MvPolynomial (Fin 4) ℤ)
    (φ : RingAut (Booleanization n)) (r : MvPolynomial (Fin n) ℤ) (hr : r ∈ GSet n)
    (P₁ P₂ P₃ : Booleanization n) (Q : Booleanization (n + 1)) (π : Equiv.Perm (Fin N))
    (hπ : ∀ j : Fin N,
      (autBooleanizationEquivPerm (n + 1) (extendAut φ r hr)).symm (sample j) = sample (π j)) :
    monteCarloVerify sample (verifierR u P₁ P₂ P₃ Q)
      (verifierS u (φ P₁) (φ P₂) (φ P₃) (signPolynomial φ r hr Q)) := by
  rw [monteCarloVerify_def, monteCarloPositiveProportion_verifierS_eq_permuted]
  have hcount :
      monteCarloPositiveCount
          (fun j ↦ (autBooleanizationEquivPerm (n + 1) (extendAut φ r hr)).symm (sample j))
          (verifierR u P₁ P₂ P₃ Q) =
        monteCarloPositiveCount sample (verifierR u P₁ P₂ P₃ Q) := by
    simp only [monteCarloPositiveCount_def, hπ]
    rw [← Finset.card_map π.toEmbedding]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.apply_symm_apply]
  rw [monteCarloPositiveProportion_def, monteCarloPositiveProportion_def, hcount, sub_self,
    abs_zero]; norm_num

/-- Over an exhaustive enumeration of `Fin m → Bool`, the Monte Carlo proportion equals the exact
deterministic proportion of positive values. -/
theorem monteCarloPositiveProportion_exhaustive {m : ℕ} (p : Booleanization m) :
    monteCarloPositiveProportion (BooleanFunction.boolCubeEquivFin m).symm p =
      positiveProportion p := by
  rw [monteCarloPositiveProportion_def, positiveProportion_def]; push_cast; congr 1; congr 1
  rw [monteCarloPositiveCount_def, quotientPositiveCount_def, quotientPositiveBooleanTuples_def,
    ← Finset.card_map (BooleanFunction.boolCubeEquivFin m).symm.toEmbedding]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.symm_symm, Equiv.symm_apply_apply]

/-! ### Deterministic Conversion of a 256-Bit Hash $H(m)$ to a Polynomial -/

/-- The $k$-th coefficient bit ($0 \le k < 5$, leftmost bits) of block $j$ ($0 \le j < 32$). -/
def hashCoeffBit (B : Fin 256 → Bool) (j : Fin 32) (k : Fin 5) : Bool := B ⟨8 * j.1 + k.1, by omega⟩
theorem hashCoeffBit_def (B : Fin 256 → Bool) (j : Fin 32) (k : Fin 5) :
    hashCoeffBit B j k = B ⟨8 * j.1 + k.1, by omega⟩ := by rfl

/-- The $k$-th variable bit ($0 \le k < 3$, rightmost bits) of block $j$ ($0 \le j < 32$). -/
def hashVarBit (B : Fin 256 → Bool) (j : Fin 32) (k : Fin 3) : Bool :=
  B ⟨8 * j.1 + 5 + k.1, by omega⟩
theorem hashVarBit_def (B : Fin 256 → Bool) (j : Fin 32) (k : Fin 3) :
    hashVarBit B j k = B ⟨8 * j.1 + 5 + k.1, by omega⟩ := by rfl

/-- Cyclic variable index in `Fin 32` assigned to the $k$-th bit of the $j$-th 3-bit block. -/
def hashVarIndex (j : Fin 32) (k : Fin 3) : Fin 32 :=
  ⟨(3 * j.1 + k.1) % 32, Nat.mod_lt _ (by decide)⟩
theorem hashVarIndex_def (j : Fin 32) (k : Fin 3) :
    hashVarIndex j k = ⟨(3 * j.1 + k.1) % 32, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Within each 3-bit block `j`, the three variable indices are pairwise distinct mod $32$. -/
theorem hashVarIndex_injective_in_block (j : Fin 32) : Function.Injective (hashVarIndex j) := by
  intro k₁ k₂ h; have hval := congrArg Fin.val h; dsimp [hashVarIndex] at hval; ext; omega

/-- Across all 32 three-bit blocks (96 bits), every variable $x_i$ ($i : \mathrm{Fin}\ 32$)
appears exactly $3$ times. -/
theorem card_preimage_hashVarIndex (i : Fin 32) :
    (Finset.univ.filter (fun jk : Fin 32 × Fin 3 ↦ hashVarIndex jk.1 jk.2 = i)).card = 3 := by
  have hcard : (Finset.univ : Finset (Fin 3)).card =
      (Finset.univ.filter (fun jk : Fin 32 × Fin 3 ↦ hashVarIndex jk.1 jk.2 = i)).card := by
    refine Finset.card_bij
      (fun t _ ↦ (⟨(i.1 + 32 * t.1) / 3, by omega⟩, ⟨(i.1 + 32 * t.1) % 3, by omega⟩))
      (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun jk hjk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hashVarIndex_def]; ext; dsimp; omega
    · have h1 := congrArg (fun p : Fin 32 × Fin 3 ↦ p.1.1) h
      have h2 := congrArg (fun p : Fin 32 × Fin 3 ↦ p.2.1) h; dsimp at h1 h2; ext; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hashVarIndex_def] at hjk
      have hval := congrArg Fin.val hjk; dsimp at hval
      refine ⟨⟨(3 * jk.1.1 + jk.2.1) / 32, by omega⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
  simpa using hcard.symm

/-- Monomial in $\mathbb{Z}[x_1, \ldots, x_{32}]$ produced from the $j$-th 3-bit block. -/
noncomputable def hashBlockMonomial (B : Fin 256 → Bool) (j : Fin 32) : MvPolynomial (Fin 32) ℤ :=
  ∏ k : Fin 3, if hashVarBit B j k then X (hashVarIndex j k) else 1
theorem hashBlockMonomial_def (B : Fin 256 → Bool) (j : Fin 32) :
    hashBlockMonomial B j =
      ∏ k : Fin 3, if hashVarBit B j k then X (hashVarIndex j k) else 1 := by rfl

/-- Each `hashBlockMonomial B j` is the square-free monomial of active variables in block `j`. -/
theorem hashBlockMonomial_eq_squareFreeMonomialOfFinset (B : Fin 256 → Bool) (j : Fin 32) :
    hashBlockMonomial B j =
      squareFreeMonomialOfFinset
        ((Finset.univ.filter (fun k : Fin 3 ↦ hashVarBit B j k = true)).image
          (hashVarIndex j)) := by
  rw [hashBlockMonomial_def, squareFreeMonomialOfFinset_def,
    Finset.prod_image (fun a _ b _ h ↦ hashVarIndex_injective_in_block j h), Finset.prod_filter]

/-- Every monomial in the support of `hashBlockMonomial B j` is square-free. -/
theorem isSquareFreeMonomial_of_mem_support_hashBlockMonomial (B : Fin 256 → Bool) (j : Fin 32)
    {m : Fin 32 →₀ ℕ} (hm : m ∈ (hashBlockMonomial B j).support) : IsSquareFreeMonomial m := by
  rw [hashBlockMonomial_eq_squareFreeMonomialOfFinset,
    squareFreeMonomialOfFinset_eq_monomial] at hm
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
  subst hm; exact isSquareFreeMonomial_sum_single_one _

/-- Each block monomial has total degree at most $3$. -/
theorem totalDegree_hashBlockMonomial_le (B : Fin 256 → Bool) (j : Fin 32) :
    (hashBlockMonomial B j).totalDegree ≤ 3 := by
  rw [hashBlockMonomial_def]
  refine (totalDegree_finsetProd Finset.univ _).trans ?_
  calc (∑ k : Fin 3, (if hashVarBit B j k then X (hashVarIndex j k) else
          (1 : MvPolynomial (Fin 32) ℤ)).totalDegree)
      ≤ ∑ _k : Fin 3, 1 := Finset.sum_le_sum (fun k _ ↦ by split_ifs <;> simp)
    _ = 3 := by decide

/-- Sum of the 5 coefficient bits in the $j$-th 8-bit block. -/
def hashCoeffBitSum (B : Fin 256 → Bool) (j : Fin 32) : ℕ :=
  ∑ k : Fin 5, if hashCoeffBit B j k then 1 else 0
theorem hashCoeffBitSum_def (B : Fin 256 → Bool) (j : Fin 32) :
    hashCoeffBitSum B j = ∑ k : Fin 5, if hashCoeffBit B j k then 1 else 0 := by rfl

/-- Integer coefficient in $\{-1, 0, 1\}$ from the 5-bit sum mod $3$ ($0 \mapsto 0$, $1 \mapsto 1$,
$2 \mapsto -1$). -/
def hashBlockCoeff (B : Fin 256 → Bool) (j : Fin 32) : ℤ :=
  if hashCoeffBitSum B j % 3 = 0 then 0 else if hashCoeffBitSum B j % 3 = 1 then 1 else -1
theorem hashBlockCoeff_def (B : Fin 256 → Bool) (j : Fin 32) :
    hashBlockCoeff B j =
      if hashCoeffBitSum B j % 3 = 0 then 0
      else if hashCoeffBitSum B j % 3 = 1 then 1 else -1 := by rfl

theorem hashBlockCoeff_eq_zero_of_mod_eq_zero {B : Fin 256 → Bool} {j : Fin 32}
    (h : hashCoeffBitSum B j % 3 = 0) : hashBlockCoeff B j = 0 := by simp [hashBlockCoeff_def, h]
theorem hashBlockCoeff_eq_one_of_mod_eq_one {B : Fin 256 → Bool} {j : Fin 32}
    (h : hashCoeffBitSum B j % 3 = 1) : hashBlockCoeff B j = 1 := by simp [hashBlockCoeff_def, h]
theorem hashBlockCoeff_eq_neg_one_of_mod_eq_two {B : Fin 256 → Bool} {j : Fin 32}
    (h : hashCoeffBitSum B j % 3 = 2) : hashBlockCoeff B j = -1 := by simp [hashBlockCoeff_def, h]

/-- Every block coefficient belongs to $\{-1, 0, 1\}$. -/
theorem hashBlockCoeff_mem (B : Fin 256 → Bool) (j : Fin 32) :
    hashBlockCoeff B j ∈ ({-1, 0, 1} : Set ℤ) := by rw [hashBlockCoeff_def]; split_ifs <;> simp

/-- Deterministic polynomial $Q \in \mathbb{Z}[x_1, \ldots, x_{32}]$ built from a 256-bit hash. -/
noncomputable def hashToPolynomial (B : Fin 256 → Bool) : MvPolynomial (Fin 32) ℤ :=
  ∑ j : Fin 32, C (hashBlockCoeff B j) * hashBlockMonomial B j
theorem hashToPolynomial_def (B : Fin 256 → Bool) :
    hashToPolynomial B = ∑ j : Fin 32, C (hashBlockCoeff B j) * hashBlockMonomial B j := by rfl

/-- Every monomial in the support of `hashToPolynomial B` is square-free. -/
theorem isSquareFreeMonomial_of_mem_support_hashToPolynomial (B : Fin 256 → Bool)
    {m : Fin 32 →₀ ℕ} (hm : m ∈ (hashToPolynomial B).support) : IsSquareFreeMonomial m := by
  rw [hashToPolynomial_def, mem_support_iff, coeff_sum] at hm
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_C_mul] at hj
  exact isSquareFreeMonomial_of_mem_support_hashBlockMonomial B j
    (mem_support_iff.mpr (right_ne_zero_of_mul hj))

/-- The polynomial $Q = \mathrm{hashToPolynomial}(B)$ has total degree at most $3$. -/
theorem totalDegree_hashToPolynomial_le (B : Fin 256 → Bool) :
    (hashToPolynomial B).totalDegree ≤ 3 := by
  rw [hashToPolynomial_def]
  refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (totalDegree_mul _ _).trans
    (by rw [totalDegree_C, zero_add]; exact totalDegree_hashBlockMonomial_le B j)

/-- Canonical image of `hashToPolynomial B` in $B(\mathbb{Z}[x_1, \ldots, x_{32}])$. -/
noncomputable def hashToBooleanization (B : Fin 256 → Bool) : Booleanization 32 :=
  toBooleanization (hashToPolynomial B)
theorem hashToBooleanization_def (B : Fin 256 → Bool) :
    hashToBooleanization B = toBooleanization (hashToPolynomial B) := by rfl

end Papers.arxiv_2306_11303
