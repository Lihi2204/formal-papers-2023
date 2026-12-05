module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04203.FormalDeformations

/-!
# Integrability of 2-Cocycles and Cohomological Rigidity of Hom-Jacobi-Jordan Algebras

Continuation of Section 5.3 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`):
counterexample to the 1D zero-twist deformation degree claim (Example 5.22), integrability of
`2`-cocycles (Definition 5.23), step-by-step formal gauge conjugation, and cohomological rigidity
when `H^2_{ad_{-1}}(A, A) = 0` (Theorem 5.24).

All proofs in this file are complete under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

section SumRangeHelpers

private def sumRange2 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) : M :=
  ∑ i ∈ Finset.range (s + 1), f i (s - i)
private def sumRange3 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → ℕ → M) : M :=
  sumRange2 s (fun i r ↦ sumRange2 r (fun b c ↦ f i b c))
private def sumRange4 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) : M :=
  sumRange2 s (fun a r ↦ sumRange3 r (fun b c d ↦ f a b c d))

private theorem sumRange2_congr {M : Type*} [AddCommMonoid M] (s : ℕ) {f g : ℕ → ℕ → M}
    (h : ∀ i ∈ Finset.range (s + 1), f i (s - i) = g i (s - i)) :
    sumRange2 s f = sumRange2 s g :=
  Finset.sum_congr rfl h

private theorem sumRange3_eq {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s g =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i), g i j (s - i - j) := by
  dsimp only [sumRange3, sumRange2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [show s - i + 1 = s + 1 - i by omega]

private theorem sumRange2_assoc_left {M : Type*} [AddCommMonoid M] (s : ℕ)
    (g : ℕ → ℕ → ℕ → M) :
    sumRange2 s (fun u k ↦ sumRange2 u (fun i b ↦ g i b k)) = sumRange3 s g := by
  rw [sumRange3_eq]; simp only [sumRange2, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      rcases p₁ with ⟨u₁, i₁⟩; rcases p₂ with ⟨u₂, i₂⟩
      have hi : i₁ = i₂ := congrArg Sigma.fst h
      have hb : u₁ - i₁ = u₂ - i₂ := congrArg Sigma.snd h
      simp only at hp₁ hp₂
      have hu : u₁ = u₂ := by omega
      subst hu hi; rfl)
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        by ext <;> simp⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show s - p.1 = s - p.2 - (p.1 - p.2) by omega])

private theorem sumRange2_swap {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) :
    sumRange2 s (fun i j ↦ f i j) = sumRange2 s (fun j i ↦ f i j) := by
  simp only [sumRange2]
  refine Finset.sum_bij (fun i _ ↦ s - i)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨s - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega)])

private theorem sumRange3_swap_12 {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s (fun i j k ↦ g i j k) = sumRange3 s (fun j i k ↦ g i j k) := by
  rw [← sumRange2_assoc_left s (fun i j k ↦ g i j k),
    ← sumRange2_assoc_left s (fun j i k ↦ g i j k)]
  exact Finset.sum_congr rfl fun u _ ↦ sumRange2_swap u (fun i j ↦ g i j (s - u))

private theorem sumRange3_swap_23 {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s (fun i j k ↦ g i j k) = sumRange3 s (fun i k j ↦ g i j k) := by
  dsimp only [sumRange3, sumRange2]
  exact Finset.sum_congr rfl fun i _ ↦ sumRange2_swap (s - i) (fun j k ↦ g i j k)

private theorem sumRange3_assoc_left {M : Type*} [AddCommMonoid M] (s : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → M) :
    sumRange2 s (fun i k ↦ sumRange3 i (fun a b c ↦ g a b c k)) = sumRange4 s g := by
  dsimp only [sumRange4, sumRange3]
  exact (sumRange2_assoc_left (M := M) s
    (fun i r k ↦ sumRange2 r fun b c ↦ g i b c k)).trans
      (sumRange2_congr s fun a _ ↦ sumRange2_assoc_left (M := M) (s - a) (fun b c d ↦ g a b c d))

private theorem sum_range_split_ends {M : Type*} [AddCommMonoid M] (r : ℕ) (hr : 1 ≤ r)
    (f : ℕ → M) (hmid : ∀ k : ℕ, 1 ≤ k → k < r → f k = 0) :
    (∑ i ∈ Finset.range (r + 1), f i) = f 0 + f r := by
  have hrange : Finset.range (r + 1) = Finset.range ((r - 1) + 1 + 1) := by congr 1; omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
  have hm : (∑ k ∈ Finset.range (r - 1), f (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact hmid (k + 1) (by omega) (by omega)
  rw [hm, zero_add, Nat.sub_add_cancel hr, add_comm]

private theorem deltaCoboundary_adNegOne_one_apply' {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {H : HomAlgebra K A} [H.IsCommutative] [IsRegular H]
    (N : A →ₗ[K] A) (hN : ∀ x : A, N (H.twist x) = H.twist (N x)) (x y : A) :
    (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
      (cochainOfLinearMap H H.toHomModule N hN)).1 ![x, y] =
    H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := by
  rw [deltaCoboundary_apply, Fin.sum_univ_two]
  have huniv : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩} := by decide
  rw [huniv, Finset.sum_singleton,
    show Fin.removeNth (0 : Fin 2) ![x, y] = ![y] by ext i; fin_cases i; rfl,
    show Fin.removeNth (1 : Fin 2) ![x, y] = ![x] by ext i; fin_cases i; rfl,
    show insertMulTwist H ![x, y] 0 1 (by decide) = ![H.mul x y] by ext i; fin_cases i; rfl]
  have hstep : ∀ w : A, IsRegular.twistZPow H (-1) (H.twist w) = w := fun w ↦ by
    rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_add]; norm_num
  simp only [HomModule.twistPow_one, alphaPowAdjointRep_apply, cochainOfLinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hstep]
  rw [HomAlgebra.IsCommutative.mul_comm y (N x), add_comm (H.mul x (N y))]

end SumRangeHelpers

/-! ### Erratum and Counterexample for the 1D Zero-Twist Deformation Claim -/

section Example521Erratum

variable (K : Type*) [Field K]

/-- The 1-dimensional multiplicative Hom-algebra `(K e, *, 0)` with `e * e = e` and `α = 0`. -/
def example521Alg : HomAlgebra K (Fin 1 → K) where
  twist := 0
  mul := LinearMap.mk₂ K (fun x y ↦ ![x 0 * y 0])
    (fun _ _ _ ↦ by ext i; fin_cases i; simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i; simp; ring)
    (fun _ _ _ ↦ by ext i; fin_cases i; simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i; simp; ring)
  map_mul' _ _ := by ext i; fin_cases i; simp

/-- `example521Alg K` is a Hom-Jacobi-Jordan algebra. -/
theorem example521Alg_isHomJacobiJordan : IsHomJacobiJordan (example521Alg K) where
  mul_comm _ _ := by ext i; fin_cases i; simp [example521Alg, mul_comm]
  hom_jacobi _ _ _ := by ext i; fin_cases i; simp [homJacobian_def, example521Alg]

/-- Any sequence `(c_i)_{i ≥ 0}` in `K` with `c_0 = 1` defines a formal deformation
`μ_t(x, y) = (∑ c_i t^i) x_0 y_0 e` of `example521Alg K`. -/
def example521Deform (c : ℕ → K) (hc : c 0 = 1) : FormalAlgDeformation (example521Alg K) where
  mul i := c i • (example521Alg K).mul; mul_zero := by simp [hc]
  map_twist' _ _ _ := by ext j; fin_cases j; simp [example521Alg]
  mul_comm' _ _ _ := by ext j; fin_cases j; simp [example521Alg, mul_comm]
  deform_eq' _ _ _ _ := Finset.sum_eq_zero fun _ _ ↦ by ext j; fin_cases j; simp [example521Alg]

private def example521Coeff (c c' : ℕ → K) : ℕ → K
  | 0 => 1
  | s + 1 =>
    (∑ i ∈ (Finset.range (s + 1)).attach, example521Coeff c c' i.1 * c (s + 1 - i.1)) -
      ∑ i ∈ (Finset.range (s + 1)).attach, ∑ j ∈ Finset.range (s + 2 - i.1),
        if h : s + 1 - i.1 - j < s + 1 then
          have _ := h
          c' j * example521Coeff c c' i.1 * example521Coeff c c' (s + 1 - i.1 - j)
        else 0
termination_by s => s
decreasing_by
  · have := Finset.mem_range.mp i.2; omega
  · have := Finset.mem_range.mp i.2; omega
  · exact h

private theorem example521Coeff_zero (c c' : ℕ → K) : example521Coeff K c c' 0 = 1 := by
  simp [example521Coeff]
private theorem example521Coeff_succ (c c' : ℕ → K) (s : ℕ) :
    example521Coeff K c c' (s + 1) =
      (∑ i ∈ Finset.range (s + 1), example521Coeff K c c' i * c (s + 1 - i)) -
        ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 2 - i),
          if s + 1 - i - j < s + 1 then
            c' j * example521Coeff K c c' i * example521Coeff K c c' (s + 1 - i - j) else 0 := by
  rw [example521Coeff, Finset.sum_attach _ (fun i ↦ example521Coeff K c c' i * c (s + 1 - i))]
  congr 1; rw [← Finset.sum_attach (Finset.range (s + 1)) (fun i ↦ ∑ j ∈ Finset.range (s + 2 - i),
    if s + 1 - i - j < s + 1 then
      c' j * example521Coeff K c c' i * example521Coeff K c c' (s + 1 - i - j) else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
private theorem example521Coeff_rec (c c' : ℕ → K) (hc : c 0 = 1) (hc' : c' 0 = 1) (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), example521Coeff K c c' i * c (s - i) =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i),
        c' j * example521Coeff K c c' i * example521Coeff K c c' (s - i - j) := by
  cases s with
  | zero => simp [example521Coeff_zero, hc, hc']
  | succ m =>
    let u := example521Coeff K c c'; let term := fun i j ↦ c' j * u i * u (m + 1 - i - j)
    conv_lhs => rw [Finset.sum_range_succ, Nat.sub_self, hc, mul_one]
    conv_rhs => rw [Finset.sum_range_succ]
    have htop : (∑ j ∈ Finset.range (m + 2 - (m + 1)), term (m + 1) j) = u (m + 1) := by
      rw [show m + 2 - (m + 1) = 1 by omega, Finset.sum_range_one]
      simp [term, hc', u, example521Coeff_zero]
    have hsplit : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2 - i), term i j) =
        u (m + 1) + ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2 - i),
          if m + 1 - i - j < m + 1 then term i j else 0 := by
      have hsum : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2 - i), term i j) =
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2 - i),
            if m + 1 - i - j = m + 1 then term i j else 0) +
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2 - i),
            if m + 1 - i - j < m + 1 then term i j else 0) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hi hj; split_ifs <;> first | omega | simp
      rw [hsum]; congr 1
      rw [Finset.sum_eq_single 0 _ (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h)]
      · rw [Finset.sum_eq_single 0 (fun j _ h ↦ ite_eq_right_iff.mpr fun h1 ↦ by omega)
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        simp [term, hc', u, example521Coeff_zero]
      · intro i _ hne; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h1 ↦ by omega
    rw [htop, hsplit, show u (m + 1) = example521Coeff K c c' (m + 1) from rfl,
      example521Coeff_succ]
    dsimp only [u, term]; ring

/-- **Erratum refutation**: any two formal deformations of `example521Alg K` are equivalent. -/
theorem example521Deform_equiv (c c' : ℕ → K) (hc : c 0 = 1) (hc' : c' 0 = 1) :
    AreEquivalentFormalAlgDeformations (example521Alg K)
      (example521Deform K c hc) (example521Deform K c' hc') := by
  refine ⟨⟨fun k ↦ example521Coeff K c c' k • LinearMap.id,
    by simp [example521Coeff_zero], fun k ↦ by ext x i; fin_cases i; simp [example521Alg], ?_⟩⟩
  intro s x y; ext idx; fin_cases idx
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, example521Deform, example521Alg,
    LinearMap.mk₂_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.cons_val_fin_one]
  rw [show (∑ i ∈ Finset.range (s + 1), example521Coeff K c c' i * (c (s - i) * (x 0 * y 0))) =
      (∑ i ∈ Finset.range (s + 1), example521Coeff K c c' i * c (s - i)) * (x 0 * y 0) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    show (∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i),
        c' j * (example521Coeff K c c' i * x 0 * (example521Coeff K c c' (s - i - j) * y 0))) =
      (∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i),
        c' j * example521Coeff K c c' i * example521Coeff K c c' (s - i - j)) * (x 0 * y 0) by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    example521Coeff_rec K c c' hc hc' s]

/-- **Counterexample to the degree-equality claim**: the order-`0` deformation (`p = 0`) and
the order-`1` deformation `μ_t = μ + t μ` (`q = 1`) of `example521Alg K` have distinct minimal
orders (`0 ≠ 1`), yet they are equivalent formal deformations. -/
theorem example521_counterexample :
    let c₀ : ℕ → K := fun | 0 => 1 | _ + 1 => 0
    let c₁ : ℕ → K := fun | 0 => 1 | 1 => 1 | _ + 2 => 0
    have hc₀ : c₀ 0 = 1 := rfl; have hc₁ : c₁ 0 = 1 := rfl
    (example521Deform K c₀ hc₀).isOrder 0 ∧ (example521Deform K c₁ hc₁).isOrder 1 ∧
      ¬ (example521Deform K c₁ hc₁).isOrder 0 ∧
      AreEquivalentFormalAlgDeformations (example521Alg K)
        (example521Deform K c₀ hc₀) (example521Deform K c₁ hc₁) := by
  intro c₀ c₁ hc₀ hc₁
  refine ⟨fun i hi ↦ by cases i with | zero => omega | succ _ => simp [example521Deform, c₀],
    fun i hi ↦ by rcases i with _ | _ | _ <;> [omega; omega; simp [example521Deform, c₁]],
    fun hord ↦ ?_, example521Deform_equiv K c₀ c₁ hc₀ hc₁⟩
  have hval := congrFun (DFunLike.congr_fun (DFunLike.congr_fun (hord 1 Nat.one_pos) ![1]) ![1]) 0
  simp [example521Deform, example521Alg, c₁] at hval

end Example521Erratum

/-! ### Integrability of `2`-Cocycles, Gauge Conjugation, and Cohomological Rigidity -/

section IntegrabilityAndRigidity

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- A `2`-cochain `f ∈ C^2_{α,α}(A, A)` is **integrable** if it arises as the linear term `μ_1`
of some formal deformation `μ` of `H`. -/
def IsIntegrableTwoCocycle (H : HomAlgebra K A) (f : HomCochain H H.toHomModule 2) : Prop :=
  ∃ μ : FormalAlgDeformation H,
    cochainOfBilinear H H.toHomModule (μ.mul 1) (μ.map_twist' 1) = f

private def stepGaugeOp (r : ℕ) (η : A →ₗ[K] A) (k : ℕ) : A →ₗ[K] A :=
  if k = 0 then LinearMap.id else if k = r then η else 0
private def stepGaugeInv (r : ℕ) (η : A →ₗ[K] A) (k : ℕ) : A →ₗ[K] A :=
  if k % r = 0 then (-1 : K) ^ (k / r) • (η ^ (k / r)) else 0
private theorem stepGaugeOp_zero (r : ℕ) (η : A →ₗ[K] A) : stepGaugeOp r η 0 = LinearMap.id := by
  simp [stepGaugeOp]
private theorem stepGaugeOp_self (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) : stepGaugeOp r η r = η := by
  simp [stepGaugeOp, show r ≠ 0 by omega]
private theorem stepGaugeOp_eq_zero_of_lt (r : ℕ) (η : A →ₗ[K] A) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k < r) : stepGaugeOp r η k = 0 := by
  simp [stepGaugeOp, show k ≠ 0 by omega, show k ≠ r by omega]
private theorem stepGaugeInv_zero (r : ℕ) (η : A →ₗ[K] A) : stepGaugeInv r η 0 = LinearMap.id := by
  simp [stepGaugeInv, Module.End.one_eq_id]
private theorem stepGaugeInv_self (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) :
    stepGaugeInv r η r = -η := by simp [stepGaugeInv, Nat.div_self (by omega : 0 < r)]
private theorem stepGaugeInv_eq_zero_of_lt (r : ℕ) (η : A →ₗ[K] A) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k < r) : stepGaugeInv r η k = 0 := by
  simp [stepGaugeInv, Nat.mod_eq_of_lt hkr, show k ≠ 0 by omega]
private theorem stepGaugeOp_comm_twist {H : HomAlgebra K A} (r : ℕ) (η : A →ₗ[K] A)
    (hη : ∀ x : A, η (H.twist x) = H.twist (η x)) (k : ℕ) :
    (stepGaugeOp r η k).comp H.twist = H.twist.comp (stepGaugeOp r η k) := by
  dsimp only [stepGaugeOp]; split_ifs <;> [rfl; (ext x; exact hη x); simp]
private theorem linearMapPow_comm_twist {H : HomAlgebra K A} (η : A →ₗ[K] A)
    (hη : ∀ x : A, η (H.twist x) = H.twist (η x)) (m : ℕ) :
    (η ^ m).comp H.twist = H.twist.comp (η ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x; simp only [LinearMap.comp_apply, pow_succ', mul_apply_eq_comp]
    have h := DFunLike.congr_fun ih x; simp only [LinearMap.comp_apply] at h; rw [h, hη]
private theorem stepGaugeInv_comm_twist {H : HomAlgebra K A} (r : ℕ) (η : A →ₗ[K] A)
    (hη : ∀ x : A, η (H.twist x) = H.twist (η x)) (k : ℕ) :
    (stepGaugeInv r η k).comp H.twist = H.twist.comp (stepGaugeInv r η k) := by
  dsimp only [stepGaugeInv]; split_ifs
  · ext x; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    have h := DFunLike.congr_fun (linearMapPow_comm_twist η hη (k / r)) x
    simp only [LinearMap.comp_apply] at h; rw [h]
  · simp
private theorem linearMapPow_comm_self (η : A →ₗ[K] A) (m : ℕ) (x : A) :
    (η ^ m) (η x) = η ((η ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, ← mul_apply_eq_comp η (η ^ m), ← pow_succ']
private theorem stepGaugeInv_comm_stepGaugeOp (r : ℕ) (η : A →ₗ[K] A) (i j : ℕ) (x : A) :
    stepGaugeInv r η i (stepGaugeOp r η j x) = stepGaugeOp r η j (stepGaugeInv r η i x) := by
  dsimp only [stepGaugeOp, stepGaugeInv]
  split_ifs <;> simp [LinearMap.smul_apply, linearMapPow_comm_self]

private theorem stepGaugeOp_mul_inv (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (n : ℕ) (x : A) :
    sumRange2 n (fun i j ↦ stepGaugeOp r η i (stepGaugeInv r η j x)) =
      if n = 0 then x else 0 := by
  simp only [sumRange2]
  cases n with
  | zero => simp [stepGaugeOp_zero, stepGaugeInv_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range (m + 1),
          stepGaugeOp r η (k + 1) (stepGaugeInv r η (m + 1 - (k + 1)) x)) =
        if r ≤ m + 1 then η (stepGaugeInv r η (m + 1 - r) x) else 0 := by
      by_cases hle : r ≤ m + 1
      · simp only [hle, ↓reduceIte]; rw [Finset.sum_eq_single (r - 1)]
        · rw [Nat.sub_add_cancel hr, stepGaugeOp_self r hr]
        · intro k _ hne; simp [stepGaugeOp, show k + 1 ≠ r by omega]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · simp only [hle, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_range] at hk; simp [stepGaugeOp, show k + 1 ≠ r by omega]
    rw [hrest, Nat.sub_zero, stepGaugeOp_zero, LinearMap.id_coe, id_eq]
    by_cases hmod : (m + 1) % r = 0
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hqpos : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => omega
      have hle : r ≤ m + 1 := by rw [hq]; exact Nat.le_mul_of_pos_right r (by omega)
      have hsub : m + 1 - r = r * (q - 1) := by
        rw [hq]; cases q with | zero => omega | succ _ => simp [Nat.mul_succ]
      have hmod' : (m + 1 - r) % r = 0 := by rw [hsub, Nat.mul_mod_right]
      have hdiv1 : (m + 1) / r = (q - 1) + 1 := by
        rw [hq, Nat.mul_div_cancel_left _ (by omega)]; omega
      have hdiv2 : (m + 1 - r) / r = q - 1 := by rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      simp only [hle, ↓reduceIte, stepGaugeInv, hmod, hmod', hdiv1, hdiv2, LinearMap.smul_apply]
      rw [pow_succ' η, mul_apply_eq_comp, map_smul, pow_succ' (-1 : K),
        neg_one_mul, neg_smul, add_neg_cancel]
    · simp only [stepGaugeInv, hmod, ↓reduceIte]
      by_cases hle : r ≤ m + 1
      · have hmod' : (m + 1 - r) % r ≠ 0 := fun h0 ↦ hmod (by
          rw [← Nat.add_sub_of_le hle, Nat.add_mod_left]; exact h0)
        simp [hle, hmod']
      · simp [hle]

private theorem stepGaugeInv_mul_op (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (n : ℕ) (x : A) :
    sumRange2 n (fun i j ↦ stepGaugeInv r η i (stepGaugeOp r η j x)) =
      if n = 0 then x else 0 := by
  rw [sumRange2_swap]; simp only [stepGaugeInv_comm_stepGaugeOp]
  exact stepGaugeOp_mul_inv r hr η n x

private def gaugeForwardMul {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (η : A →ₗ[K] A) (s : ℕ) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K
    (fun x y ↦ sumRange4 s fun a b c d ↦
      stepGaugeOp r η a (μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y)))
    (fun _ _ _ ↦ by
      simp only [sumRange4, sumRange3, sumRange2, map_add, LinearMap.add_apply,
        Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [sumRange4, sumRange3, sumRange2, map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [sumRange4, sumRange3, sumRange2, map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [sumRange4, sumRange3, sumRange2, map_smul, Finset.smul_sum])

private theorem gaugeForwardMul_apply {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (η : A →ₗ[K] A) (s : ℕ) (x y : A) :
    gaugeForwardMul μ r η s x y =
      sumRange4 s fun a b c d ↦
        stepGaugeOp r η a (μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y)) := rfl

private theorem gaugeForwardMul_inv_cancel {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (k : ℕ) (x y : A) :
    sumRange2 k (fun u v ↦ stepGaugeInv r η u (gaugeForwardMul μ r η v x y)) =
      sumRange3 k (fun b c d ↦ μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y)) := by
  have h1 : (sumRange2 k fun u v ↦ stepGaugeInv r η u (gaugeForwardMul μ r η v x y)) =
      sumRange3 k fun u a t ↦ stepGaugeInv r η u (stepGaugeOp r η a
        (sumRange3 t fun b c d ↦ μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y))) := by
    simp only [gaugeForwardMul_apply, sumRange4, sumRange3, sumRange2, map_sum]
  rw [h1, sumRange3_swap_12, sumRange3_swap_23, sumRange3_swap_12, sumRange3_swap_23]
  dsimp only [sumRange3, sumRange2]; rw [Finset.sum_eq_single k]
  · simp [stepGaugeInv_zero, stepGaugeOp_zero]
  · intro t ht hne; rw [Finset.mem_range] at ht
    have h0 := stepGaugeInv_mul_op r hr η (k - t)
      (sumRange3 t fun b c d ↦ μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y))
    dsimp only [sumRange3] at h0; simpa [sumRange2, show k - t ≠ 0 by omega] using h0
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem

private theorem gaugeForward_triple_expand {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (hη : ∀ x : A, η (H.twist x) = H.twist (η x))
    (s : ℕ) (x y z : A) :
    sumRange2 s (fun i k ↦
      gaugeForwardMul μ r η i (gaugeForwardMul μ r η k x y) (H.twist z)) =
    sumRange2 s (fun a t ↦ stepGaugeOp r η a
      (sumRange3 t fun u v q ↦ sumRange2 q fun w m ↦ sumRange2 m fun i j ↦
        μ.mul i (μ.mul j (stepGaugeInv r η u x) (stepGaugeInv r η v y))
          (H.twist (stepGaugeInv r η w z)))) := by
  let K := fun a b c d k ↦
    stepGaugeOp r η a (μ.mul b (stepGaugeInv r η c (gaugeForwardMul μ r η k x y))
      (stepGaugeInv r η d (H.twist z)))
  let T := fun u v w i j ↦
    μ.mul i (μ.mul j (stepGaugeInv r η u x) (stepGaugeInv r η v y))
      (H.twist (stepGaugeInv r η w z))
  have h0 : (sumRange2 s fun i k ↦
        gaugeForwardMul μ r η i (gaugeForwardMul μ r η k x y) (H.twist z)) =
      sumRange2 s fun i k ↦ sumRange2 i fun a q ↦ sumRange3 q fun b c d ↦ K a b c d k := rfl
  rw [h0, sumRange2_assoc_left (M := A) s (fun a q k ↦ sumRange3 q fun b c d ↦ K a b c d k)]
  change (∑ a ∈ Finset.range (s + 1),
      sumRange2 (s - a) fun q k ↦ sumRange3 q fun b c d ↦ K a b c d k) =
    ∑ a ∈ Finset.range (s + 1), stepGaugeOp r η a
      (sumRange3 (s - a) fun u v q ↦ sumRange2 q fun w m ↦ sumRange2 m fun i j ↦ T u v w i j)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sumRange2_swap (s - a) (fun q k ↦ sumRange3 q fun b c d ↦ K a b c d k)]
  have hpull : (sumRange2 (s - a) fun k q ↦ sumRange3 q fun b c d ↦ K a b c d k) =
      stepGaugeOp r η a (sumRange2 (s - a) fun k q ↦ sumRange3 q fun b c d ↦
        μ.mul b (stepGaugeInv r η c (gaugeForwardMul μ r η k x y))
          (stepGaugeInv r η d (H.twist z))) := by
    simp only [sumRange3, sumRange2, map_sum, K]
  rw [hpull]; congr 1
  have hinner : ∀ b d : ℕ,
      (sumRange2 (s - a - b - d) fun u v ↦
        μ.mul b (stepGaugeInv r η u (gaugeForwardMul μ r η v x y))
          (stepGaugeInv r η d (H.twist z))) =
      μ.mul b (sumRange3 (s - a - b - d) fun f g h ↦
          μ.mul f (stepGaugeInv r η g x) (stepGaugeInv r η h y))
        (H.twist (stepGaugeInv r η d z)) := fun b d ↦ by
    have hpull_inner : (sumRange2 (s - a - b - d) fun u v ↦
          μ.mul b (stepGaugeInv r η u (gaugeForwardMul μ r η v x y))
            (stepGaugeInv r η d (H.twist z))) =
        μ.mul b (sumRange2 (s - a - b - d) fun u v ↦
            stepGaugeInv r η u (gaugeForwardMul μ r η v x y))
          (stepGaugeInv r η d (H.twist z)) := by
      simp only [sumRange2, map_sum, LinearMap.sum_apply]
    have htw : stepGaugeInv r η d (H.twist z) = H.twist (stepGaugeInv r η d z) :=
      DFunLike.congr_fun (stepGaugeInv_comm_twist r η hη d) z
    rw [hpull_inner, gaugeForwardMul_inv_cancel μ r hr η (s - a - b - d) x y, htw]
  let F := fun b c d k ↦
    μ.mul b (stepGaugeInv r η c (gaugeForwardMul μ r η k x y))
      (stepGaugeInv r η d (H.twist z))
  have h1 : (sumRange2 (s - a) fun k q ↦ sumRange3 q fun b c d ↦ F b c d k) =
      sumRange2 (s - a) (fun d r ↦ sumRange4 r fun b f g h ↦ T g h d b f) := by
    rw [sumRange2_swap (s - a) (fun k q ↦ sumRange3 q fun b c d ↦ F b c d k)]
    change sumRange2 (s - a) (fun j i ↦ sumRange2 j fun b r ↦ sumRange2 r fun c d ↦ F b c d i) = _
    rw [sumRange2_assoc_left (M := A) (s - a) (fun b r k ↦ sumRange2 r fun c d ↦ F b c d k)]
    have h1a : (sumRange3 (s - a) fun b r k ↦ sumRange2 r fun c d ↦ F b c d k) =
        sumRange3 (s - a) fun b d m ↦ sumRange2 m fun c k ↦ F b c d k :=
      sumRange2_congr (s - a) fun b _ ↦
        (sumRange2_congr (s - a - b) fun r _ ↦
          sumRange2_swap r (fun c d ↦ F b c d (s - a - b - r))).trans
          (sumRange2_assoc_left (M := A) (s - a - b) (fun d c k ↦ F b c d k))
    rw [h1a, sumRange3_swap_12 (M := A) (s - a)
      (fun b d m ↦ sumRange2 m fun c k ↦ F b c d k)]
    refine sumRange2_congr (s - a) fun d _ ↦ sumRange2_congr (s - a - d) fun b _ ↦ ?_
    have hcomm : s - a - d - b = s - a - b - d := Nat.sub_right_comm _ _ _
    have hi := hinner b d
    rw [← hcomm] at hi
    simpa [F, T, sumRange3, sumRange2, map_sum, LinearMap.sum_apply] using hi
  have h3 : ∀ d : ℕ, sumRange4 (s - a - d) (fun b f g h ↦ T g h d b f) =
      sumRange4 (s - a - d) (fun u v i j ↦ T u v d i j) := fun d ↦ by
    have h3a := sumRange3_assoc_left (M := A) (s - a - d) (fun b f g h ↦ T g h d b f)
    have h3b : (sumRange2 (s - a - d) fun u h ↦ sumRange3 u fun b f g ↦ T g h d b f) =
        sumRange2 (s - a - d) fun u h ↦ sumRange3 u fun g b f ↦ T g h d b f :=
      sumRange2_congr (s - a - d) fun u _ ↦ by
        rw [sumRange3_swap_23 u (fun b f g ↦ T g (s - a - d - u) d b f),
          sumRange3_swap_12 u (fun b g f ↦ T g (s - a - d - u) d b f)]
    have h3c : (sumRange4 (s - a - d) fun g b f h ↦ T g h d b f) =
        sumRange4 (s - a - d) (fun u v i j ↦ T u v d i j) :=
      sumRange2_congr (s - a - d) fun g _ ↦ by
        dsimp only
        rw [sumRange3_swap_23 (s - a - d - g) (fun b f h ↦ T g h d b f),
          sumRange3_swap_12 (s - a - d - g) (fun b h f ↦ T g h d b f)]
    rw [← h3a, h3b, sumRange3_assoc_left (M := A) (s - a - d) (fun g b f h ↦ T g h d b f)]
    exact h3c
  have h3' : (sumRange2 (s - a) fun d r ↦ sumRange4 r fun b f g h ↦ T g h d b f) =
      sumRange2 (s - a) fun d r ↦ sumRange4 r fun u v i j ↦ T u v d i j :=
    sumRange2_congr (s - a) fun d _ ↦ h3 d
  rw [h1, h3', sumRange2_swap (s - a) (fun d r ↦ sumRange4 r fun u v i j ↦ T u v d i j)]
  change sumRange2 (s - a) (fun r d ↦ sumRange2 r fun u m ↦ sumRange3 m fun v i j ↦ T u v d i j) = _
  rw [sumRange2_assoc_left (M := A) (s - a) (fun u m d ↦ sumRange3 m fun v i j ↦ T u v d i j)]
  refine sumRange2_congr (s - a) fun u _ ↦ ?_
  change sumRange2 (s - a - u) (fun b c ↦
    sumRange2 b fun v p ↦ sumRange2 p fun i j ↦ T u v c i j) = _
  rw [sumRange2_assoc_left (M := A) (s - a - u) (fun v p d ↦ sumRange2 p fun i j ↦ T u v d i j),
    sumRange3_swap_23 (M := A) (s - a - u) (fun v p d ↦ sumRange2 p fun i j ↦ T u v d i j)]
  rfl

private def gaugeConjugate {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (hη : ∀ x : A, η (H.twist x) = H.twist (η x)) :
    FormalAlgDeformation H where
  mul := gaugeForwardMul μ r η
  mul_zero := by
    ext x y; simp [gaugeForwardMul, sumRange4, sumRange3, sumRange2, stepGaugeOp_zero,
      stepGaugeInv_zero, μ.mul_zero]
  map_twist' s x y := by
    simp only [gaugeForwardMul, LinearMap.mk₂_apply, sumRange4, sumRange3, sumRange2, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := DFunLike.congr_fun (stepGaugeInv_comm_twist r η hη c) x
    have hd := DFunLike.congr_fun (stepGaugeInv_comm_twist r η hη (s - a - b - c)) y
    have ha := DFunLike.congr_fun (stepGaugeOp_comm_twist r η hη a)
      (μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η (s - a - b - c) y))
    simp only [LinearMap.comp_apply] at hc hd ha; rw [hc, hd, μ.map_twist', ha]
  mul_comm' s x y := by
    simp only [gaugeForwardMul, LinearMap.mk₂_apply, sumRange4, sumRange3]
    refine sumRange2_congr s fun a _ ↦ sumRange2_congr (s - a) fun b _ ↦ ?_
    rw [sumRange2_swap]; refine sumRange2_congr (s - a - b) fun c _ ↦ ?_
    rw [μ.mul_comm' b (stepGaugeInv r η (s - a - b - c) x) (stepGaugeInv r η c y)]
  deform_eq' s x y z := by
    change sumRange2 s (fun i k ↦
      gaugeForwardMul μ r η i (gaugeForwardMul μ r η k x y) (H.twist z) +
        gaugeForwardMul μ r η i (gaugeForwardMul μ r η k y z) (H.twist x) +
        gaugeForwardMul μ r η i (gaugeForwardMul μ r η k z x) (H.twist y)) = 0
    simp only [sumRange2, Finset.sum_add_distrib]
    change
      sumRange2 s (fun i k ↦ gaugeForwardMul μ r η i (gaugeForwardMul μ r η k x y) (H.twist z)) +
      sumRange2 s (fun i k ↦ gaugeForwardMul μ r η i (gaugeForwardMul μ r η k y z) (H.twist x)) +
      sumRange2 s (fun i k ↦ gaugeForwardMul μ r η i (gaugeForwardMul μ r η k z x) (H.twist y)) = 0
    rw [gaugeForward_triple_expand μ r hr η hη s x y z,
      gaugeForward_triple_expand μ r hr η hη s y z x,
      gaugeForward_triple_expand μ r hr η hη s z x y]
    simp only [sumRange2, ← Finset.sum_add_distrib, ← map_add]
    refine Finset.sum_eq_zero fun a _ ↦ ?_; rw [← map_zero (stepGaugeOp r η a)]; congr 1
    let T := fun x' y' z' u v w i j ↦
      μ.mul i (μ.mul j (stepGaugeInv r η u x') (stepGaugeInv r η v y'))
        (H.twist (stepGaugeInv r η w z'))
    change sumRange3 (s - a) (fun u v q ↦ sumRange3 q fun w i j ↦ T x y z u v w i j) +
      sumRange3 (s - a) (fun u v q ↦ sumRange3 q fun w i j ↦ T y z x u v w i j) +
      sumRange3 (s - a) (fun u v q ↦ sumRange3 q fun w i j ↦ T z x y u v w i j) = 0
    have hcycle : ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → A),
        sumRange3 (s - a) (fun u v q ↦ sumRange3 q fun w i j ↦ G u v w i j) =
          sumRange3 (s - a) (fun v w q ↦ sumRange3 q fun u i j ↦ G u v w i j) := by
      intro G
      have hflat : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → A),
          sumRange3 (s - a) (fun u v q ↦ sumRange3 q fun w i j ↦ F u v w i j) =
            sumRange2 (s - a) (fun t p ↦
              sumRange3 t (fun u v w ↦ sumRange2 p (fun i j ↦ F u v w i j))) := fun F ↦
        (sumRange3_assoc_left (s - a) (fun u v w p ↦ sumRange2 p (fun i j ↦ F u v w i j))).symm
      rw [hflat G, hflat (fun v w u i j ↦ G u v w i j)]
      refine sumRange2_congr (s - a) fun t _ ↦ ?_
      rw [sumRange3_swap_12 t, sumRange3_swap_23 t]
    rw [hcycle (T y z x), hcycle (fun u v w ↦ T y z x w u v), hcycle (T z x y)]
    simp only [sumRange3_eq, ← Finset.sum_add_distrib, T]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
      Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Finset.mem_range] at hu hv hw
    rw [show s - a - u - v + 1 - w = s - a - u - v - w + 1 by omega]
    exact μ.deform_eq' (s - a - u - v - w) (stepGaugeInv r η u x) (stepGaugeInv r η v y)
      (stepGaugeInv r η w z)

private def gaugeConjugateEquiv {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (hη : ∀ x : A, η (H.twist x) = H.twist (η x)) :
    FormalAlgDeformationEquiv H μ (gaugeConjugate μ r hr η hη) where
  toLinearMap := stepGaugeOp r η; toLinearMap_zero := stepGaugeOp_zero r η
  comm_twist' := stepGaugeOp_comm_twist r η hη
  equiv_eq' s x y := by
    let M := fun b u d i k ↦
      μ.mul b (stepGaugeInv r η u (stepGaugeOp r η i x))
        (stepGaugeInv r η d (stepGaugeOp r η k y))
    rw [← sumRange3_eq s (fun i j k ↦
      (gaugeConjugate μ r hr η hη).mul j (stepGaugeOp r η i x) (stepGaugeOp r η k y))]
    change sumRange2 s (fun i k ↦ stepGaugeOp r η i (μ.mul k x y)) =
      sumRange3 s (fun i j k ↦
        (gaugeConjugate μ r hr η hη).mul j (stepGaugeOp r η i x) (stepGaugeOp r η k y))
    simp only [gaugeConjugate, gaugeForwardMul_apply]
    rw [sumRange3_swap_12 s]
    have hstep1 : (sumRange3 s fun j i k ↦ sumRange4 j fun a b c d ↦
          stepGaugeOp r η a (M b c d i k)) =
        sumRange2 s fun j m ↦ sumRange2 j fun a q ↦ stepGaugeOp r η a
          (sumRange2 m fun i k ↦ sumRange3 q fun b u d ↦ M b u d i k) := by
      refine sumRange2_congr s fun j _ ↦ ?_; dsimp only
      dsimp only [sumRange4, sumRange3, sumRange2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [map_sum]
    rw [hstep1, sumRange2_assoc_left (M := A) s (fun a q m ↦ stepGaugeOp r η a
      (sumRange2 m fun i k ↦ sumRange3 q fun b u d ↦ M b u d i k))]
    refine sumRange2_congr s fun a _ ↦ ?_; dsimp only
    have hpull_a : (sumRange2 (s - a) fun q m ↦ stepGaugeOp r η a
          (sumRange2 m fun i k ↦ sumRange3 q fun b u d ↦ M b u d i k)) =
        stepGaugeOp r η a (sumRange2 (s - a) fun q m ↦
          sumRange2 m fun i k ↦ sumRange3 q fun b u d ↦ M b u d i k) := by
      simp only [sumRange2, map_sum]
    rw [hpull_a]; congr 1
    have hpull_ik : (sumRange2 (s - a) fun q m ↦ sumRange2 m fun i k ↦
          sumRange3 q fun b u d ↦ M b u d i k) =
        sumRange2 (s - a) fun q m ↦ sumRange3 q fun b u d ↦
          sumRange2 m fun i k ↦ M b u d i k := by
      refine sumRange2_congr (s - a) fun q _ ↦ ?_
      dsimp only [sumRange3, sumRange2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hpull_ik, sumRange3_assoc_left (M := A) (s - a)
      (fun b u d m ↦ sumRange2 m fun i k ↦ M b u d i k)]
    symm; dsimp only [sumRange4]
    have hinner_b : ∀ b : ℕ,
        (sumRange3 (s - a - b) fun u d m ↦ sumRange2 m fun i k ↦ M b u d i k) =
        if s - a - b = 0 then μ.mul b x y else 0 := by
      intro b
      rw [sumRange3_swap_23 (s - a - b) (fun u d m ↦ sumRange2 m fun i k ↦ M b u d i k)]
      have hpair : (sumRange3 (s - a - b) fun u m d ↦ sumRange2 m fun i k ↦ M b u d i k) =
          sumRange2 (s - a - b) fun m_ui m_dk ↦
            μ.mul b (sumRange2 m_ui fun u i ↦ stepGaugeInv r η u (stepGaugeOp r η i x))
              (sumRange2 m_dk fun d k ↦ stepGaugeInv r η d (stepGaugeOp r η k y)) := by
        have h1 : (sumRange3 (s - a - b) fun u m d ↦ sumRange2 m fun i k ↦ M b u d i k) =
            sumRange2 (s - a - b) fun u p ↦ sumRange3 p fun i k d ↦ M b u d i k :=
          sumRange2_congr (s - a - b) fun u _ ↦
            sumRange2_assoc_left (M := A) (s - a - b - u) (fun i k d ↦ M b u d i k)
        have h2 : (sumRange2 (s - a - b) fun u p ↦ sumRange3 p fun i k d ↦ M b u d i k) =
            sumRange3 (s - a - b) fun u i q' ↦ sumRange2 q' fun d k ↦ M b u d i k :=
          sumRange2_congr (s - a - b) fun u _ ↦
            sumRange3_swap_23 (s - a - b - u) (fun i k d ↦ M b u d i k)
        rw [h1, h2, ← sumRange2_assoc_left (M := A) (s - a - b)
          (fun u i q' ↦ sumRange2 q' fun d k ↦ M b u d i k)]
        refine sumRange2_congr (s - a - b) fun m_ui _ ↦ ?_
        simp only [sumRange2, M, map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      rw [hpair]
      simp only [stepGaugeInv_mul_op r hr η]
      dsimp only [sumRange2]
      rw [Finset.sum_eq_single 0]
      · simp only [↓reduceIte, Nat.sub_zero]; split_ifs <;> [rfl; simp]
      · intro m _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
    have hsum_b : (sumRange2 (s - a) fun b r' ↦
          sumRange3 r' fun u d m ↦ sumRange2 m fun i k ↦ M b u d i k) =
        sumRange2 (s - a) fun b _ ↦ if s - a - b = 0 then μ.mul b x y else 0 :=
      sumRange2_congr (s - a) fun b _ ↦ hinner_b b
    rw [hsum_b]
    simp only [sumRange2]
    rw [Finset.sum_eq_single (s - a)]
    · simp
    · intro b hb hne; rw [Finset.mem_range] at hb; simp [show s - a - b ≠ 0 by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem gaugeConjugate_mul_lt {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (hη : ∀ x : A, η (H.twist x) = H.twist (η x))
    (hvan : ∀ j : ℕ, 1 ≤ j → j < r → μ.mul j = 0) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) :
    (gaugeConjugate μ r hr η hη).mul k = 0 := by
  ext x y; change sumRange4 k (fun a b c d ↦
    stepGaugeOp r η a (μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y))) = 0
  simp only [sumRange4, sumRange3, sumRange2]
  refine Finset.sum_eq_zero fun a ha ↦ ?_; rw [Finset.mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0; simp only [stepGaugeOp_zero, LinearMap.id_coe, id_eq]
    refine Finset.sum_eq_zero fun b hb ↦ ?_; rw [Finset.mem_range] at hb
    by_cases hb0 : b = 0
    · subst hb0; refine Finset.sum_eq_zero fun c hc ↦ ?_; rw [Finset.mem_range] at hc
      by_cases hc0 : c = 0
      · subst hc0; simp only [Nat.sub_zero]; rw [stepGaugeInv_eq_zero_of_lt r η hk1 hkr]; simp
      · rw [stepGaugeInv_eq_zero_of_lt r η (by omega) (by omega)]; simp
    · rw [hvan b (by omega) (by omega)]; simp
  · rw [stepGaugeOp_eq_zero_of_lt r η (by omega) (by omega)]; simp

private theorem gaugeConjugate_mul_self {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (r : ℕ) (hr : 1 ≤ r) (η : A →ₗ[K] A) (hη : ∀ x : A, η (H.twist x) = H.twist (η x))
    (hvan : ∀ j : ℕ, 1 ≤ j → j < r → μ.mul j = 0) (x y : A) :
    (gaugeConjugate μ r hr η hη).mul r x y =
      μ.mul r x y - (H.mul (η x) y + H.mul x (η y) - η (H.mul x y)) := by
  change sumRange4 r (fun a b c d ↦
    stepGaugeOp r η a (μ.mul b (stepGaugeInv r η c x) (stepGaugeInv r η d y))) = _
  simp only [sumRange4, sumRange3, sumRange2]
  rw [sum_range_split_ends r hr _ fun k hk1 hkr ↦ by simp [stepGaugeOp_eq_zero_of_lt r η hk1 hkr]]
  simp only [Nat.sub_zero, Nat.sub_self, stepGaugeOp_self r hr, stepGaugeOp_zero]
  rw [sum_range_split_ends r hr _ fun k hk1 hkr ↦ by simp [hvan k hk1 hkr]]
  simp only [Nat.sub_zero, Nat.sub_self]
  rw [sum_range_split_ends r hr _ fun k hk1 hkr ↦ by simp [stepGaugeInv_eq_zero_of_lt r η hk1 hkr]]
  simp only [Nat.sub_zero, Nat.sub_self, stepGaugeInv_self r hr, stepGaugeInv_zero, zero_add,
    Finset.sum_range_one, LinearMap.id_coe, id_eq, LinearMap.neg_apply, map_neg, μ.mul_zero]
  abel

private def oneCochainToLinear {H : HomAlgebra K A} (φ : HomCochain H H.toHomModule 1) :
    A →ₗ[K] A where
  toFun x := φ.1 ![x]
  map_add' x₁ x₂ := by
    have hu : ∀ z : A, Function.update (![0] : Fin 1 → A) 0 z = ![z] := fun _ ↦ by
      ext i; fin_cases i; rfl
    have h := φ.1.map_update_add ![0] 0 x₁ x₂; rwa [hu (x₁ + x₂), hu x₁, hu x₂] at h
  map_smul' c x := by
    have hu : ∀ z : A, Function.update (![0] : Fin 1 → A) 0 z = ![z] := fun _ ↦ by
      ext i; fin_cases i; rfl
    have h := φ.1.map_update_smul ![0] 0 c x; rwa [hu (c • x), hu x] at h

private theorem oneCochainToLinear_comm_twist {H : HomAlgebra K A}
    (φ : HomCochain H H.toHomModule 1) (x : A) :
    oneCochainToLinear φ (H.twist x) = H.twist (oneCochainToLinear φ x) := by
  have ht : (fun i : Fin 1 ↦ H.twist ((![x] : Fin 1 → A) i)) = ![H.twist x] := by
    ext i; fin_cases i; rfl
  have h := φ.2 ![x]; rwa [ht] at h

private theorem cochainOfLinearMap_oneCochainToLinear {H : HomAlgebra K A}
    (φ : HomCochain H H.toHomModule 1) :
    cochainOfLinearMap H H.toHomModule (oneCochainToLinear φ)
      (oneCochainToLinear_comm_twist φ) = φ := by
  ext v; rw [show v = ![v 0] by ext i; fin_cases i; rfl]; rfl

/-- Integrability of a `2`-cocycle depends only on its cohomology class in `H^2_{ad_{-1}}(A, A)`. -/
theorem isIntegrableTwoCocycle_of_sub_mem_coboundary {H : HomAlgebra K A}
    [H.IsCommutative] [IsRegular H] {f g : HomCochain H H.toHomModule 2}
    (hfg : g - f ∈ HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2)
    (hf : IsIntegrableTwoCocycle H f) : IsIntegrableTwoCocycle H g := by
  rcases hf with ⟨μ, rfl⟩
  have hgf : cochainOfBilinear H H.toHomModule (μ.mul 1) (μ.map_twist' 1) - g ∈
      HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
    simpa [neg_sub] using Submodule.neg_mem _ hfg
  rcases hgf with ⟨⟨φ, _⟩, hφ_eq⟩
  let η := oneCochainToLinear φ; have hη := oneCochainToLinear_comm_twist φ
  refine ⟨gaugeConjugate μ 1 le_rfl η hη, ?_⟩
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  change (gaugeConjugate μ 1 le_rfl η hη).mul 1 (v 0) (v 1) = g.1 ![v 0, v 1]
  rw [gaugeConjugate_mul_self μ 1 le_rfl η hη (fun _ h1 h2 ↦ by omega)]
  have hd : (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1 φ).1 ![v 0, v 1] =
      (cochainOfBilinear H H.toHomModule (μ.mul 1) (μ.map_twist' 1) - g).1 ![v 0, v 1] :=
    congrArg (fun c ↦ c.1 ![v 0, v 1]) hφ_eq
  rw [← cochainOfLinearMap_oneCochainToLinear φ, deltaCoboundary_adNegOne_one_apply'] at hd
  simp only [Submodule.coe_sub, sub_apply, cochainOfBilinear_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hd; rw [hd]; abel

/-- **Erratum counterexample for the non-coboundary linear-term claim**: over any regular
Hom-Jacobi-Jordan algebra `H` with `H^2_{ad_{-1}}(A, A) = {0}` (such as `Fin 0 → K`), no
deformation equivalent to the trivial one has its linear term outside `B^2_{ad_{-1}}`. -/
theorem theorem523_part1_counterexample {H : HomAlgebra K A} [IsHomJacobiJordan H] [IsRegular H]
    (hH2 : Subsingleton (ZigzagCohomology H H.toHomModule (alphaPowAdjointRep H (-1)) 2)) :
    ¬ ∃ μ' : FormalAlgDeformation H,
      AreEquivalentFormalAlgDeformations H (FormalAlgDeformation.trivial H) μ' ∧
      cochainOfBilinear H H.toHomModule (μ'.mul 1) (μ'.map_twist' 1) ∉
        HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
  rintro ⟨μ', _, hnot⟩
  have hq : (Submodule.Quotient.mk
      ⟨cochainOfBilinear H H.toHomModule (μ'.mul 1) (μ'.map_twist' 1), μ'.first_mem_cocycleTwo⟩ :
      ZigzagCohomology H H.toHomModule (alphaPowAdjointRep H (-1)) 2) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hq; exact hnot hq

end IntegrabilityAndRigidity

section ZeroDimCounterexample

variable (K : Type*) [Field K]

/-- The zero-dimensional regular Hom-Jacobi-Jordan algebra `Fin 0 → K`. -/
def zeroDimHomAlg : HomAlgebra K (Fin 0 → K) where
  twist := LinearMap.id; mul := 0; map_mul' _ _ := rfl

instance instIsHomJacobiJordanZeroDim : IsHomJacobiJordan (zeroDimHomAlg K) where
  mul_comm _ _ := rfl; hom_jacobi _ _ _ := by simp [homJacobian_def, zeroDimHomAlg]

instance instIsRegularZeroDim : IsRegular (zeroDimHomAlg K) where
  bijective_twist := Function.bijective_id

/-- Concrete instantiation on `zeroDimHomAlg K` (`Fin 0 → K`), refuting the literal claim. -/
theorem theorem523_part1_counterexample_punit :
    ¬ ∃ μ' : FormalAlgDeformation (zeroDimHomAlg K),
      AreEquivalentFormalAlgDeformations (zeroDimHomAlg K)
        (FormalAlgDeformation.trivial (zeroDimHomAlg K)) μ' ∧
      cochainOfBilinear (zeroDimHomAlg K) (zeroDimHomAlg K).toHomModule
          (μ'.mul 1) (μ'.map_twist' 1) ∉
        HomCoboundary (zeroDimHomAlg K) (zeroDimHomAlg K).toHomModule
          (alphaPowAdjointRep (zeroDimHomAlg K) (-1)) 2 :=
  theorem523_part1_counterexample ⟨fun a b ↦ by
    refine Quotient.inductionOn' a fun f ↦ Quotient.inductionOn' b fun g ↦ ?_
    congr 2; ext v u; exact Fin.elim0 u⟩

end ZeroDimCounterexample

section RigidDichotomy

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

private noncomputable def rigidSeq {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (hstep : ∀ (m : ℕ) (μm : FormalAlgDeformation H),
      AreEquivalentFormalAlgDeformations H μ μm → (∀ k : ℕ, 1 ≤ k → k ≤ m → μm.mul k = 0) →
      ∃ (μnext : FormalAlgDeformation H) (Ψ : FormalAlgDeformationEquiv H μm μnext),
        (∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → μnext.mul k = 0) ∧
        (∀ s : ℕ, s ≤ m → Ψ.toLinearMap s = if s = 0 then LinearMap.id else 0)) :
    (m : ℕ) → Σ μm : FormalAlgDeformation H,
      { _Φ : FormalAlgDeformationEquiv H μ μm // ∀ k : ℕ, 1 ≤ k → k ≤ m → μm.mul k = 0 } :=
  Nat.rec ⟨μ, ⟨FormalAlgDeformationEquiv.refl μ, fun _ h1 h2 ↦ by simp at h2; omega⟩⟩
    (fun m ih ↦
      let step := hstep m ih.1 ⟨ih.2.1⟩ ih.2.2
      ⟨Classical.choose step, ⟨(Classical.choose (Classical.choose_spec step)).trans ih.2.1,
        (Classical.choose_spec (Classical.choose_spec step)).1⟩⟩)

/-- **Sharp repaired dichotomy**: every formal deformation `μ` of a regular Hom-Jacobi-Jordan
algebra `H` is either trivial or equivalent to a formal deformation `μ'` whose first nonzero
positive component occurs at some degree `r ≥ 1` and represents a nonzero cohomology class in
`H^2_{ad_{-1}}(A, A)`. -/
theorem formalDeform_equiv_trivial_or_noncoboundary_lead {H : HomAlgebra K A}
    [IsHomJacobiJordan H] [IsRegular H] (μ : FormalAlgDeformation H) :
    IsTrivialFormalAlgDeformation H μ ∨
      ∃ (r : ℕ) (μ' : FormalAlgDeformation H),
        1 ≤ r ∧ AreEquivalentFormalAlgDeformations H μ μ' ∧
        (∀ k : ℕ, 1 ≤ k → k < r → μ'.mul k = 0) ∧
        cochainOfBilinear H H.toHomModule (μ'.mul r) (μ'.map_twist' r) ∈
          (HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 : Set _) \
            (HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 : Set _) := by
  by_cases hlead : ∃ (r : ℕ) (μ' : FormalAlgDeformation H),
      1 ≤ r ∧ AreEquivalentFormalAlgDeformations H μ μ' ∧
      (∀ k : ℕ, 1 ≤ k → k < r → μ'.mul k = 0) ∧
      cochainOfBilinear H H.toHomModule (μ'.mul r) (μ'.map_twist' r) ∈
        (HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 : Set _) \
          (HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 : Set _)
  · exact Or.inr hlead
  · left
    have hstep : ∀ (m : ℕ) (μm : FormalAlgDeformation H),
        AreEquivalentFormalAlgDeformations H μ μm → (∀ k : ℕ, 1 ≤ k → k ≤ m → μm.mul k = 0) →
        ∃ (μnext : FormalAlgDeformation H) (Ψ : FormalAlgDeformationEquiv H μm μnext),
          (∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → μnext.mul k = 0) ∧
          (∀ s : ℕ, s ≤ m → Ψ.toLinearMap s = if s = 0 then LinearMap.id else 0) := by
      intro m μm heqm hvanm
      let c := cochainOfBilinear H H.toHomModule (μm.mul (m + 1)) (μm.map_twist' (m + 1))
      have hcoc : c ∈ HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 :=
        μm.lead_mem_cocycleTwo (m + 1) (by omega) (fun k hk1 hk2 ↦ hvanm k hk1 (by omega))
      have hcob : c ∈ HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
        by_contra hnot
        exact hlead ⟨m + 1, μm, by omega, heqm, fun k hk1 hk2 ↦ hvanm k hk1 (by omega),
          ⟨hcoc, hnot⟩⟩
      rcases hcob with ⟨⟨φ, _⟩, hφ_eq⟩
      let η := oneCochainToLinear φ; have hη := oneCochainToLinear_comm_twist φ
      refine ⟨gaugeConjugate μm (m + 1) (by omega) η hη,
        gaugeConjugateEquiv μm (m + 1) (by omega) η hη, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hlt : k < m + 1
        · exact gaugeConjugate_mul_lt μm (m + 1) (by omega) η hη
            (fun j hj1 hj2 ↦ hvanm j hj1 (by omega)) hk1 hlt
        · have hkeq : k = m + 1 := by omega
          subst hkeq; ext x y
          rw [gaugeConjugate_mul_self μm (m + 1) (by omega) η hη
            (fun j hj1 hj2 ↦ hvanm j hj1 (by omega))]
          have hd : (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1 φ).1 ![x, y] =
              c.1 ![x, y] := congrArg (fun u ↦ u.1 ![x, y]) hφ_eq
          rw [← cochainOfLinearMap_oneCochainToLinear φ,
            deltaCoboundary_adNegOne_one_apply'] at hd
          simp only [cochainOfBilinear_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c] at hd
          rw [hd, sub_self, LinearMap.zero_apply, LinearMap.zero_apply]
      · intro s hs; change stepGaugeOp (m + 1) η s = _; dsimp only [stepGaugeOp]
        split_ifs with h0 h1 <;> first | rfl | omega
    let seq := rigidSeq μ hstep
    have hstab : ∀ (s d : ℕ), (seq (s + d)).2.1.toLinearMap s = (seq s).2.1.toLinearMap s := by
      intro s d; induction d with
      | zero => rfl
      | succ d ih =>
        have hstep_eq :
            (seq (s + (d + 1))).2.1.toLinearMap s = (seq (s + d)).2.1.toLinearMap s := by
          rw [show s + (d + 1) = (s + d) + 1 by omega]
          let step := hstep (s + d) (seq (s + d)).1 ⟨(seq (s + d)).2.1⟩ (seq (s + d)).2.2
          let Ψ := Classical.choose (Classical.choose_spec step)
          have hΨ := (Classical.choose_spec (Classical.choose_spec step)).2
          ext x; dsimp only [seq]
          have hrec : rigidSeq μ hstep ((s + d) + 1) =
              ⟨Classical.choose step, ⟨Ψ.trans (rigidSeq μ hstep (s + d)).2.1,
                (Classical.choose_spec (Classical.choose_spec step)).1⟩⟩ := rfl
          rw [hrec]; simp only [FormalAlgDeformationEquiv.trans_toLinearMap, LinearMap.sum_apply,
            LinearMap.comp_apply]
          rw [Finset.sum_eq_single 0]
          · rw [hΨ 0 (Nat.zero_le _)]; simp
          · intro i hi hne; rw [Finset.mem_range] at hi; rw [hΨ i (by omega)]
            split_ifs with h0 <;> [exact absurd h0 hne; simp]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) hmem
        rw [hstep_eq, ih]
    refine ⟨⟨fun s ↦ (seq s).2.1.toLinearMap s, (seq 0).2.1.toLinearMap_zero,
      fun k ↦ (seq k).2.1.comm_twist' k, fun s x y ↦ ?_⟩⟩
    have hL : (∑ i ∈ Finset.range (s + 1), (seq i).2.1.toLinearMap i (μ.mul (s - i) x y)) =
        ∑ i ∈ Finset.range (s + 1), (seq s).2.1.toLinearMap i (μ.mul (s - i) x y) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have h := hstab i (s - i); rw [Nat.add_sub_of_le (by omega)] at h; rw [← h]
    rw [hL, (seq s).2.1.equiv_eq' s x y]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    have hmul : (seq s).1.mul j = (FormalAlgDeformation.trivial H).mul j := by
      cases j with
      | zero => exact (seq s).1.mul_zero
      | succ j' => exact (seq s).2.2 (j' + 1) (by omega) (by omega)
    have h1 : (seq s).2.1.toLinearMap i = (seq i).2.1.toLinearMap i := by
      have h := hstab i (s - i); rwa [Nat.add_sub_of_le (by omega)] at h
    have h2 : (seq s).2.1.toLinearMap (s - i - j) =
        (seq (s - i - j)).2.1.toLinearMap (s - i - j) := by
      have h := hstab (s - i - j) (i + j); rwa [show s - i - j + (i + j) = s by omega] at h
    rw [hmul, h1, h2]

/-- **Cohomological rigidity**: if `H^2_{ad_{-1}}(A, A) = {0}`, then every formal deformation
of a regular Hom-Jacobi-Jordan algebra `H` is trivial. -/
theorem formalDeform_trivial_of_subsingleton_H2 {H : HomAlgebra K A}
    [IsHomJacobiJordan H] [IsRegular H]
    (hH2 : Subsingleton (ZigzagCohomology H H.toHomModule (alphaPowAdjointRep H (-1)) 2))
    (μ : FormalAlgDeformation H) : IsTrivialFormalAlgDeformation H μ := by
  rcases formalDeform_equiv_trivial_or_noncoboundary_lead μ with htriv | ⟨r, μ', _, _, _, hmem⟩
  · exact htriv
  · exfalso
    have hq : (Submodule.Quotient.mk
        ⟨cochainOfBilinear H H.toHomModule (μ'.mul r) (μ'.map_twist' r), hmem.1⟩ :
        ZigzagCohomology H H.toHomModule (alphaPowAdjointRep H (-1)) 2) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at hq; exact hmem.2 hq

end RigidDichotomy

end Papers.arxiv_2308_04203
