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

public import Papers.arxiv_2308_04203.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Zigzag Cohomology of Hom-Jacobi-Jordan Algebras

Formalization of Sections 4.1–4.2 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`):
cochain spaces, symmetric and $\alpha$-skew-symmetric cochains, the zigzag coboundary operators
$d^n_\rho$ and $\delta^n_\rho$, the coboundary vanishing identities in low degrees (together with a
counterexample in degree $3$ without skew-symmetry), low-degree cohomology interpretations ($H^0$,
$H^1$), and explicit $H^1$ computations and corrections on concrete $2$-dimensional and
$3$-dimensional examples (Sections 4.3–4.4 on central extensions and $\alpha^s$-adjoint
representations are in `Papers.arxiv_2308_04203.CentralExtensions`).

## Main declarations

- `Papers.arxiv_2308_04203.HomCochain`, `Papers.arxiv_2308_04203.SymHomCochain`,
  `Papers.arxiv_2308_04203.AlphaSkewHomCochain`, `Papers.arxiv_2308_04203.HomCochainZero`:
  equivariant multilinear cochain spaces.
- `Papers.arxiv_2308_04203.dZero`, `Papers.arxiv_2308_04203.deltaZero`,
  `Papers.arxiv_2308_04203.dCoboundary`, `Papers.arxiv_2308_04203.deltaCoboundary`:
  the zigzag coboundary operators.
- `Papers.arxiv_2308_04203.dCoboundary_comp_deltaCoboundary_one`,
  `Papers.arxiv_2308_04203.dCoboundary_comp_deltaCoboundary`,
  `Papers.arxiv_2308_04203.theorem42_degree3_counterexample`,
  `Papers.arxiv_2308_04203.ZigzagCohomology`: coboundary vanishing, degree-3 counterexample, and
  zigzag cohomology spaces.
- `Papers.arxiv_2308_04203.example44_part1_cocycle_eq`,
  `Papers.arxiv_2308_04203.example44_part1_coboundary_eq_bot`,
  `Papers.arxiv_2308_04203.example44_part2_cocycle_eq`,
  `Papers.arxiv_2308_04203.validExample3D_coboundaryOne_lt_cocycleOne`: explicit $H^1$
  computations and corrections on the 2D and 3D examples.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

section Cochains

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The space `C^n_{α,φ}(A, V)` of `n`-multilinear maps `f : A^n → V` commuting with the twisting
maps: `f (α(x_1), ..., α(x_n)) = φ (f (x_1, ..., x_n))`. -/
def HomCochain (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ) :
    Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) V) where
  carrier := {f | ∀ x : Fin n → A, f (fun i ↦ H.twist (x i)) = M.twist (f x)}
  zero_mem' x := by simp
  add_mem' {f g} hf hg x := by simp [hf x, hg x]
  smul_mem' r {f} hf x := by simp [hf x]

/-- Membership characterization for `HomCochain`. -/
@[simp, grind =]
theorem mem_homCochain_iff (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ)
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) V) :
    f ∈ HomCochain H M n ↔ ∀ x : Fin n → A, f (fun i ↦ H.twist (x i)) = M.twist (f x) :=
  Iff.rfl

/-- The subspace `S^n_{α,φ}(A, V)` of symmetric `n`-Hom-cochains. -/
def SymHomCochain (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ) :
    Submodule K (HomCochain H M n) where
  carrier := {f | ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → A), f.1 (x ∘ σ) = f.1 x}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg σ x := by
    change f.1 (x ∘ σ) + g.1 (x ∘ σ) = f.1 x + g.1 x
    rw [hf σ x, hg σ x]
  smul_mem' r {f} hf σ x := by
    change r • f.1 (x ∘ σ) = r • f.1 x
    rw [hf σ x]

/-- Membership characterization for `SymHomCochain`. -/
@[simp, grind =]
theorem mem_symHomCochain_iff (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ)
    (f : HomCochain H M n) :
    f ∈ SymHomCochain H M n ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → A), f.1 (x ∘ σ) = f.1 x :=
  Iff.rfl

/-- The subspace `A^n_{α,φ}(A, V)` of `α`-skew-symmetric `n`-Hom-cochains satisfying
`f(..., x_i, ..., α(x_j), ...) = -f(..., x_j, ..., α(x_i), ...)` for `i ≠ j`. -/
def AlphaSkewHomCochain (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ) :
    Submodule K (HomCochain H M n) where
  carrier := {f | ∀ (i j : Fin n), i ≠ j → ∀ x : Fin n → A,
    f.1 (Function.update (Function.update x i (x i)) j (H.twist (x j))) =
      -f.1 (Function.update (Function.update x i (x j)) j (H.twist (x i)))}
  zero_mem' _ _ _ _ := by simp
  add_mem' {f g} hf hg i j hij x := by
    change f.1 _ + g.1 _ = -(f.1 _ + g.1 _)
    rw [hf i j hij x, hg i j hij x]
    abel
  smul_mem' r {f} hf i j hij x := by
    change r • f.1 _ = -(r • f.1 _)
    rw [hf i j hij x, smul_neg]

/-- Membership characterization for `AlphaSkewHomCochain`. -/
@[simp, grind =]
theorem mem_alphaSkewHomCochain_iff (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ)
    (f : HomCochain H M n) :
    f ∈ AlphaSkewHomCochain H M n ↔ ∀ (i j : Fin n), i ≠ j → ∀ x : Fin n → A,
      f.1 (Function.update (Function.update x i (x i)) j (H.twist (x j))) =
        -f.1 (Function.update (Function.update x i (x j)) j (H.twist (x i))) :=
  Iff.rfl

/-- Simplified `α`-skew-symmetry identity using `Function.update x i (x i) = x`. -/
theorem AlphaSkewHomCochain.map_swap_twist {H : HomAlgebra K A} {M : HomModule K V} {n : ℕ}
    (f : AlphaSkewHomCochain H M n) {i j : Fin n} (hij : i ≠ j) (x : Fin n → A) :
    f.1.1 (Function.update x j (H.twist (x j))) =
      -f.1.1 (Function.update (Function.update x i (x j)) j (H.twist (x i))) := by
  have h := f.2 i j hij x
  rwa [Function.update_eq_self] at h

/-- The degree-`0` cochain space `C^0_{α,φ}(A, V) = {v ∈ V | φ(v) = v}`. -/
def HomCochainZero (M : HomModule K V) : Submodule K V where
  carrier := {v : V | M.twist v = v}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change M.twist (u + v) = u + v
    rw [map_add, show M.twist u = u from hu, show M.twist v = v from hv]
  smul_mem' r {v} hv := by
    change M.twist (r • v) = r • v
    rw [map_smul, show M.twist v = v from hv]

/-- Membership characterization for `HomCochainZero`. -/
@[simp, grind =]
theorem mem_homCochainZero_iff (M : HomModule K V) (v : V) :
    v ∈ HomCochainZero M ↔ M.twist v = v :=
  Iff.rfl

/-- Package a `K`-linear map `D : A →ₗ[K] V` commuting with twists as a `1`-Hom-cochain. -/
def cochainOfLinearMap (H : HomAlgebra K A) (M : HomModule K V)
    (D : A →ₗ[K] V) (hD : ∀ x : A, D (H.twist x) = M.twist (D x)) : HomCochain H M 1 :=
  ⟨{ toFun := fun x ↦ D (x 0)
     map_update_add' := fun _ i _ _ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp
     map_update_smul' := fun _ i _ _ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp },
   fun x ↦ hD (x 0)⟩

/-- Evaluation of `cochainOfLinearMap`. -/
@[simp, grind =]
theorem cochainOfLinearMap_apply (H : HomAlgebra K A) (M : HomModule K V)
    (D : A →ₗ[K] V) (hD : ∀ x : A, D (H.twist x) = M.twist (D x)) (x : Fin 1 → A) :
    (cochainOfLinearMap H M D hD).1 x = D (x 0) := rfl

/-- Package a twist-equivariant bilinear map `θ : A →ₗ[K] A →ₗ[K] V` as a `2`-Hom-cochain. -/
def cochainOfBilinear (H : HomAlgebra K A) (M : HomModule K V)
    (θ : A →ₗ[K] A →ₗ[K] V) (hθ : ∀ x y : A, θ (H.twist x) (H.twist y) = M.twist (θ x y)) :
    HomCochain H M 2 :=
  ⟨{ toFun := fun x ↦ θ (x 0) (x 1)
     map_update_add' := fun _ i _ _ ↦ by fin_cases i <;> simp
     map_update_smul' := fun _ i _ _ ↦ by fin_cases i <;> simp },
   fun x ↦ hθ (x 0) (x 1)⟩

/-- Evaluation of `cochainOfBilinear`. -/
@[simp, grind =]
theorem cochainOfBilinear_apply (H : HomAlgebra K A) (M : HomModule K V)
    (θ : A →ₗ[K] A →ₗ[K] V) (hθ : ∀ x y : A, θ (H.twist x) (H.twist y) = M.twist (θ x y))
    (x : Fin 2 → A) :
    (cochainOfBilinear H M θ hθ).1 x = θ (x 0) (x 1) := rfl

end Cochains

/-! ### Coboundary Operators `d^n_ρ` and `δ^n_ρ` -/

section Coboundary

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Degree-`0` coboundary operator `d^0_ρ(v)(x) = ρ(x)(v)`. -/
def dZero {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (v : HomCochainZero M) : HomCochain H M 1 :=
  cochainOfLinearMap H M (ρ.act.flip v.1) fun x ↦ by
    simp only [LinearMap.flip_apply]
    calc ρ.act (H.twist x) v.1 = ρ.act (H.twist x) (M.twist v.1) := by rw [v.2]
      _ = M.twist (ρ.act x v.1) := (ρ.map_twist x v.1).symm

/-- Evaluation of `dZero`. -/
@[simp, grind =]
theorem dZero_apply {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (v : HomCochainZero M) (x : Fin 1 → A) :
    (dZero ρ v).1 x = ρ.act (x 0) v.1 := rfl

/-- Degree-`0` `δ`-coboundary operator `δ^0_ρ = d^0_ρ`. -/
def deltaZero {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (v : HomCochainZero M) : HomCochain H M 1 :=
  dZero ρ v

/-- Evaluation of `deltaZero`. -/
@[simp, grind =]
theorem deltaZero_apply {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (v : HomCochainZero M) (x : Fin 1 → A) :
    (deltaZero ρ v).1 x = ρ.act (x 0) v.1 := rfl

/-- `K`-linear map packaging `deltaZero ρ`. -/
noncomputable def deltaZeroLinearMap {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) : HomCochainZero M →ₗ[K] HomCochain H M 1 where
  toFun := deltaZero ρ
  map_add' a b := by ext x; exact map_add (ρ.act (x 0)) a.1 b.1
  map_smul' c a := by ext x; exact map_smul (ρ.act (x 0)) c a.1

/-- For `i < j` in `Fin (n + 1)`, the index `j' : Fin n` satisfying `i.succAbove j' = j`. -/
def sndIndexOfLt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) : Fin n :=
  j.pred (Fin.ne_zero_of_lt hij)

/-- `i.succAbove (sndIndexOfLt hij) = j`. -/
theorem succAbove_sndIndexOfLt {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    i.succAbove (sndIndexOfLt hij) = j := by
  ext
  have hij' : i.1 < j.1 := Fin.lt_def.mp hij
  dsimp only [Fin.succAbove, sndIndexOfLt]
  split_ifs with h
  · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h; omega
  · simp only [Fin.val_succ, Fin.val_pred]; omega

/-- Remove two entries `i < j` from `x : Fin (n + 1) → A`, producing a tuple of length `n - 1`. -/
def removeTwo {n : ℕ} (x : Fin (n + 1) → A) (i j : Fin (n + 1)) (hij : i < j) :
    Fin (n - 1) → A :=
  have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
  Fin.removeNth ((sndIndexOfLt hij).cast (by omega))
    ((Fin.removeNth i x) ∘ Fin.cast (by omega))

/-- The `n`-tuple `(x_i * x_j, α(x_0), ..., \widehat{α(x_i)}, ..., \widehat{α(x_j)}, ..., α(x_n))`
for `i < j` in `Fin (n + 1)`. -/
def insertMulTwist (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    (i j : Fin (n + 1)) (hij : i < j) : Fin n → A :=
  have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
  (Fin.cons (H.mul (x i) (x j)) (fun r : Fin (n - 1) ↦ H.twist (removeTwo x i j hij r))) ∘
    Fin.cast (by omega)

private theorem insertMulTwist_twist (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    (i j : Fin (n + 1)) (hij : i < j) :
    insertMulTwist H (fun k ↦ H.twist (x k)) i j hij =
      fun q ↦ H.twist (insertMulTwist H x i j hij q) := by
  ext q
  have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
  simp only [insertMulTwist, Function.comp_apply]
  refine Fin.cases ?_ (fun r ↦ ?_) (q.cast (by omega))
  · simp
  · simp [removeTwo, Fin.removeNth]

private theorem insertMulTwist_update_fst (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    (i j : Fin (n + 1)) (hij : i < j) (z : A) :
    have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
    insertMulTwist H (Function.update x i z) i j hij =
      Function.update (insertMulTwist H x i j hij) ⟨0, hn⟩
        (insertMulTwist H (Function.update x i z) i j hij ⟨0, hn⟩) := by
  have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
  ext q
  by_cases hq : q = ⟨0, hn⟩
  · subst hq; simp
  · rw [Function.update_of_ne hq]
    have hq' : q.cast (by omega : n = (n - 1) + 1) ≠ 0 :=
      fun h0 ↦ hq (Fin.ext (by simpa using congrArg Fin.val h0))
    obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hq'
    simp only [insertMulTwist, Function.comp_apply, ← hr, Fin.cons_succ, removeTwo,
      Fin.removeNth_update]

private theorem insertMulTwist_update_snd (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    (i j : Fin (n + 1)) (hij : i < j) (z : A) :
    have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
    insertMulTwist H (Function.update x j z) i j hij =
      Function.update (insertMulTwist H x i j hij) ⟨0, hn⟩
        (insertMulTwist H (Function.update x j z) i j hij ⟨0, hn⟩) := by
  have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
  ext q
  by_cases hq : q = ⟨0, hn⟩
  · subst hq; simp
  · rw [Function.update_of_ne hq]
    have hq' : q.cast (by omega : n = (n - 1) + 1) ≠ 0 :=
      fun h0 ↦ hq (Fin.ext (by simpa using congrArg Fin.val h0))
    obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hq'
    simp only [insertMulTwist, Function.comp_apply, ← hr, Fin.cons_succ]
    congr 1
    have hrem : (Fin.removeNth i (Function.update x j z)) ∘ Fin.cast (by omega : (n - 1) + 1 = n) =
        Function.update ((Fin.removeNth i x) ∘ Fin.cast (by omega))
          ((sndIndexOfLt hij).cast (by omega)) z := by
      ext u
      by_cases hu' : u = (sndIndexOfLt hij).cast (by omega)
      · subst hu'; simp [Fin.removeNth, succAbove_sndIndexOfLt hij]
      · have hne : i.succAbove (u.cast (by omega)) ≠ j := by
          intro h; apply hu'
          have h' : i.succAbove (u.cast (by omega)) = i.succAbove (sndIndexOfLt hij) :=
            h.trans (succAbove_sndIndexOfLt hij).symm
          have h'' := (Fin.strictMono_succAbove i).injective h'
          ext; simpa using congrArg Fin.val h''
        simp [Fin.removeNth, hne, hu']
    simp only [removeTwo, hrem, Fin.removeNth_update]

private def otherIndexOfNe {n : ℕ} {i j k : Fin (n + 1)} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) : Fin n :=
  have hij' : i.1 < j.1 := Fin.lt_def.mp hij
  have hki' : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
  have hkj' : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
  ⟨if k.1 < i.1 then k.1 + 1 else if k.1 < j.1 then k.1 else k.1 - 1, by
    split_ifs <;> omega⟩

private theorem insertMulTwist_apply_of_pos (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    {i j : Fin (n + 1)} (hij : i < j) (q : Fin n) (hq : 0 < q.1) :
    ∃ idx : Fin (n + 1),
      idx.1 = (if q.1 - 1 < i.1 then q.1 - 1 else if q.1 < j.1 then q.1 else q.1 + 1) ∧
      insertMulTwist H x i j hij q = H.twist (x idx) := by
  have hij' : i.1 < j.1 := Fin.lt_def.mp hij
  have hn : 1 ≤ n := by omega
  have hq' : q.cast (by omega : n = (n - 1) + 1) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hq'
  have hr_val : r.1 + 1 = q.1 := by
    have := congrArg Fin.val hr
    simp only [Fin.val_succ, Fin.val_cast] at this
    exact this
  refine ⟨i.succAbove ((((sndIndexOfLt hij).cast (by omega)).succAbove r).cast (by omega)),
    ?_, ?_⟩
  · dsimp only [Fin.succAbove, sndIndexOfLt]
    split_ifs <;>
      simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ, Fin.val_pred, Fin.lt_def] at * <;>
      omega
  · simp only [insertMulTwist, Function.comp_apply, ← hr, Fin.cons_succ]
    rfl

private theorem insertMulTwist_update_other (H : HomAlgebra K A) {n : ℕ} (x : Fin (n + 1) → A)
    {i j k : Fin (n + 1)} (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (z : A) :
    insertMulTwist H (Function.update x k z) i j hij =
      Function.update (insertMulTwist H x i j hij) (otherIndexOfNe hij hki hkj) (H.twist z) := by
  have hij' : i.1 < j.1 := Fin.lt_def.mp hij
  have hki' : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
  have hkj' : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
  ext q
  by_cases hq0 : q.1 = 0
  · have hne : q ≠ otherIndexOfNe hij hki hkj := by
      intro h; have := congrArg Fin.val h
      simp only [otherIndexOfNe] at this; split_ifs at this <;> omega
    rw [Function.update_of_ne hne]
    have hq_eq : q = ⟨0, Nat.zero_lt_of_ne_zero (by omega)⟩ := Fin.ext hq0
    rw [hq_eq]
    simp [insertMulTwist, hki.symm, hkj.symm]
  · have hq_pos : 0 < q.1 := by omega
    obtain ⟨idx1, hidx1, heq1⟩ := insertMulTwist_apply_of_pos H (Function.update x k z) hij q hq_pos
    obtain ⟨idx2, hidx2, heq2⟩ := insertMulTwist_apply_of_pos H x hij q hq_pos
    have hidx : idx1 = idx2 := Fin.ext (hidx1.trans hidx2.symm)
    subst hidx
    rw [heq1]
    by_cases hq : q = otherIndexOfNe hij hki hkj
    · rw [hq, Function.update_self]
      have hk_eq : idx1 = k := by
        have hqv := congrArg Fin.val hq
        simp only [otherIndexOfNe] at hqv
        ext; split_ifs at hqv hidx1 <;> omega
      subst hk_eq; simp
    · rw [Function.update_of_ne hq, heq2]
      have hne_k : idx1 ≠ k := by
        intro hk_eq
        apply hq
        ext
        simp only [otherIndexOfNe]
        have := congrArg Fin.val hk_eq
        split_ifs at hidx1 ⊢ <;> omega
      simp [hne_k]

/-- The `i`-th representation action summand `ρ(α^n(x_i))(f(x_0, ..., x̂_i, ..., x_n))`
in `d^n_ρ f`. -/
def coboundaryTermOne (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) (i : Fin (n + 1)) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ A) V where
  toFun x := ρ.act (H.twistPow n (x i)) (f.1 (Fin.removeNth i x))
  map_update_add' m k a b := by
    obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (n + 1))› (instDecidableEqFin (n + 1))
    rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨r, h⟩
    · subst k
      have hrem : ∀ z : A, Fin.removeNth i (Function.update m i z) = Fin.removeNth i m :=
        fun z ↦ by ext r; simp [Fin.removeNth]
      simp [hrem]
    · subst k
      simp only [Function.update_of_ne (Fin.succAbove_ne i r).symm,
        Fin.removeNth_update_succAbove, f.1.map_update_add, map_add]
  map_update_smul' m k c a := by
    obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (n + 1))› (instDecidableEqFin (n + 1))
    rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨r, h⟩
    · subst k
      have hrem : ∀ z : A, Fin.removeNth i (Function.update m i z) = Fin.removeNth i m :=
        fun z ↦ by ext r; simp [Fin.removeNth]
      simp [hrem]
    · subst k
      simp only [Function.update_of_ne (Fin.succAbove_ne i r).symm,
        Fin.removeNth_update_succAbove, f.1.map_update_smul, map_smul]

/-- The `(i, j)`-th multiplication summand `f(x_i * x_j, α(x_0), ..., x̂_i, ..., x̂_j, ..., α(x_n))`
in `d^n_ρ f`. -/
def coboundaryTermTwo (H : HomAlgebra K A) (M : HomModule K V) (n : ℕ)
    (f : HomCochain H M n) (i j : Fin (n + 1)) (hij : i < j) :
    MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ A) V where
  toFun x := f.1 (insertMulTwist H x i j hij)
  map_update_add' m k a b := by
    obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (n + 1))› (instDecidableEqFin (n + 1))
    have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
    by_cases hki : k = i
    · subst k
      rw [insertMulTwist_update_fst H m i j hij (a + b),
        insertMulTwist_update_fst H m i j hij a, insertMulTwist_update_fst H m i j hij b]
      have h0 : insertMulTwist H (Function.update m i (a + b)) i j hij ⟨0, hn⟩ =
          insertMulTwist H (Function.update m i a) i j hij ⟨0, hn⟩ +
            insertMulTwist H (Function.update m i b) i j hij ⟨0, hn⟩ := by
        simp [insertMulTwist, hij.ne']
      rw [h0, f.1.map_update_add]
    · by_cases hkj : k = j
      · subst k
        rw [insertMulTwist_update_snd H m i j hij (a + b),
          insertMulTwist_update_snd H m i j hij a, insertMulTwist_update_snd H m i j hij b]
        have h0 : insertMulTwist H (Function.update m j (a + b)) i j hij ⟨0, hn⟩ =
            insertMulTwist H (Function.update m j a) i j hij ⟨0, hn⟩ +
              insertMulTwist H (Function.update m j b) i j hij ⟨0, hn⟩ := by
          simp [insertMulTwist, hij.ne]
        rw [h0, f.1.map_update_add]
      · rw [insertMulTwist_update_other H m hij hki hkj (a + b),
          insertMulTwist_update_other H m hij hki hkj a,
          insertMulTwist_update_other H m hij hki hkj b, map_add, f.1.map_update_add]
  map_update_smul' m k c a := by
    obtain rfl := Subsingleton.elim ‹DecidableEq (Fin (n + 1))› (instDecidableEqFin (n + 1))
    have hn : 1 ≤ n := by have := Fin.lt_def.mp hij; omega
    by_cases hki : k = i
    · subst k
      rw [insertMulTwist_update_fst H m i j hij (c • a),
        insertMulTwist_update_fst H m i j hij a]
      have h0 : insertMulTwist H (Function.update m i (c • a)) i j hij ⟨0, hn⟩ =
          c • insertMulTwist H (Function.update m i a) i j hij ⟨0, hn⟩ := by
        simp [insertMulTwist, hij.ne']
      rw [h0, f.1.map_update_smul]
    · by_cases hkj : k = j
      · subst k
        rw [insertMulTwist_update_snd H m i j hij (c • a),
          insertMulTwist_update_snd H m i j hij a]
        have h0 : insertMulTwist H (Function.update m j (c • a)) i j hij ⟨0, hn⟩ =
            c • insertMulTwist H (Function.update m j a) i j hij ⟨0, hn⟩ := by
          simp [insertMulTwist, hij.ne]
        rw [h0, f.1.map_update_smul]
      · rw [insertMulTwist_update_other H m hij hki hkj (c • a),
          insertMulTwist_update_other H m hij hki hkj a, map_smul, f.1.map_update_smul]

/-- The `d`-coboundary operator `d^n_ρ : C^n_{α,φ}(A, V) → C^{n+1}_{α,φ}(A, V)` (incorporating
equivariance with respect to the twisting endomorphisms). -/
def dCoboundary (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) :
    HomCochain H M (n + 1) :=
  ⟨(∑ i : Fin (n + 1), coboundaryTermOne H M ρ n f i) +
      ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
        coboundaryTermTwo H M n f p.1.1 p.1.2 p.2,
   by
     intro x
     simp only [add_apply, sum_apply, map_add, map_sum]
     congr 1
     · refine Finset.sum_congr rfl fun i _ ↦ ?_
       simp only [coboundaryTermOne, MultilinearMap.coe_mk]
       have hrem : Fin.removeNth i (fun k ↦ H.twist (x k)) =
           fun r ↦ H.twist (Fin.removeNth i x r) := rfl
       rw [hrem, f.2, ← HomModule.twistPow_succ_apply' H.toHomModule,
         HomModule.twistPow_succ_apply H.toHomModule, ← ρ.map_twist]
     · refine Finset.sum_congr rfl fun p _ ↦ ?_
       simp only [coboundaryTermTwo, MultilinearMap.coe_mk]
       rw [insertMulTwist_twist, f.2]⟩

/-- Evaluation of `dCoboundary`. -/
theorem dCoboundary_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) (x : Fin (n + 1) → A) :
    (dCoboundary H M ρ n f).1 x =
      (∑ i : Fin (n + 1), ρ.act (H.twistPow n (x i)) (f.1 (Fin.removeNth i x))) +
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          f.1 (insertMulTwist H x p.1.1 p.1.2 p.2) := by
  simp [dCoboundary, coboundaryTermOne, coboundaryTermTwo]

/-- Equivariance of `d^n_ρ f` with respect to the twisting maps. -/
theorem dCoboundary_map_twist (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) (x : Fin (n + 1) → A) :
    (dCoboundary H M ρ n f).1 (fun i ↦ H.twist (x i)) =
      M.twist ((dCoboundary H M ρ n f).1 x) :=
  (dCoboundary H M ρ n f).2 x

/-- The `δ`-coboundary operator `δ^n_ρ : C^n_{α,φ}(A, V) → C^{n+1}_{α,φ}(A, V)` (incorporating
equivariance with respect to the twisting endomorphisms). -/
def deltaCoboundary (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) :
    HomCochain H M (n + 1) :=
  ⟨(∑ i : Fin (n + 1), coboundaryTermOne H M ρ n f i) -
      ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
        coboundaryTermTwo H M n f p.1.1 p.1.2 p.2,
   by
     intro x
     simp only [sub_apply, sum_apply, map_sub, map_sum]
     congr 1
     · refine Finset.sum_congr rfl fun i _ ↦ ?_
       simp only [coboundaryTermOne, MultilinearMap.coe_mk]
       have hrem : Fin.removeNth i (fun k ↦ H.twist (x k)) =
           fun r ↦ H.twist (Fin.removeNth i x r) := rfl
       rw [hrem, f.2, ← HomModule.twistPow_succ_apply' H.toHomModule,
         HomModule.twistPow_succ_apply H.toHomModule, ← ρ.map_twist]
     · refine Finset.sum_congr rfl fun p _ ↦ ?_
       simp only [coboundaryTermTwo, MultilinearMap.coe_mk]
       rw [insertMulTwist_twist, f.2]⟩

/-- Evaluation of `deltaCoboundary`. -/
theorem deltaCoboundary_apply (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) (x : Fin (n + 1) → A) :
    (deltaCoboundary H M ρ n f).1 x =
      (∑ i : Fin (n + 1), ρ.act (H.twistPow n (x i)) (f.1 (Fin.removeNth i x))) -
        ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2},
          f.1 (insertMulTwist H x p.1.1 p.1.2 p.2) := by
  simp [deltaCoboundary, coboundaryTermOne, coboundaryTermTwo]

/-- Equivariance of `δ^n_ρ g` with respect to the twisting maps. -/
theorem deltaCoboundary_map_twist (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (g : HomCochain H M n) (x : Fin (n + 1) → A) :
    (deltaCoboundary H M ρ n g).1 (fun i ↦ H.twist (x i)) =
      M.twist ((deltaCoboundary H M ρ n g).1 x) :=
  (deltaCoboundary H M ρ n g).2 x

/-- `K`-linear map packaging `dCoboundary H M ρ n`. -/
def dCoboundaryLinearMap (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) : HomCochain H M n →ₗ[K] HomCochain H M (n + 1) where
  toFun := dCoboundary H M ρ n
  map_add' _ _ := by
    ext; simp only [Submodule.coe_add, add_apply, dCoboundary_apply, map_add,
      Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    ext; simp only [Submodule.coe_smul, smul_apply, dCoboundary_apply, map_smul,
      RingHom.id_apply, Finset.smul_sum, smul_add]

/-- `K`-linear map packaging `deltaCoboundary H M ρ n` restricted to `AlphaSkewHomCochain`. -/
def deltaCoboundaryLinearMap (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) :
    AlphaSkewHomCochain H M n →ₗ[K] HomCochain H M (n + 1) where
  toFun f := deltaCoboundary H M ρ n f.1
  map_add' _ _ := by
    ext; simp only [Submodule.coe_add, add_apply, deltaCoboundary_apply, map_add,
      Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    ext; simp only [Submodule.coe_smul, smul_apply, deltaCoboundary_apply, map_smul,
      RingHom.id_apply, Finset.smul_sum, smul_sub]

end Coboundary

/-! ### Coboundary Vanishing and Zigzag Cohomology -/

section Cohomology

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem sum_orderedPair {m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : {p : Fin m × Fin m // p.1 < p.2} → M) :
    (∑ p, g p) =
      ∑ a : Fin m, ∑ b : Fin m, if h : a < b then g ⟨(a, b), h⟩ else 0 := by
  let f : Fin m × Fin m → M := fun q ↦ if h : q.1 < q.2 then g ⟨q, h⟩ else 0
  have h1 : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, g p) =
      ∑ p : {p : Fin m × Fin m // p.1 < p.2}, f p.1 :=
    Finset.sum_congr rfl fun p _ ↦ by
      dsimp [f]; split_ifs with h
      · rfl
      · exact absurd p.2 h
  have h2 : (∑ p : {p : Fin m × Fin m // p.1 < p.2}, f p.1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), f q :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp [f]; split_ifs <;> rfl

private theorem sum_orderedPair_two {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 2 × Fin 2 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ := by
  rw [sum_orderedPair, Fin.sum_univ_two]; simp [Fin.sum_univ_two]

private theorem sum_orderedPair_three {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 3 × Fin 3 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(1, 2), by decide⟩ := by
  rw [sum_orderedPair, Fin.sum_univ_three]; simp [Fin.sum_univ_three, add_assoc]

private theorem sum_orderedPair_four {M : Type*} [AddCommMonoid M]
    (g : {p : Fin 4 × Fin 4 // p.1 < p.2} → M) :
    (∑ p, g p) = g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ + g ⟨(0, 3), by decide⟩ +
      g ⟨(1, 2), by decide⟩ + g ⟨(1, 3), by decide⟩ + g ⟨(2, 3), by decide⟩ := by
  rw [sum_orderedPair, Fin.sum_univ_four]; simp [Fin.sum_univ_four, add_assoc]

private theorem delta_two_apply {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (f : HomCochain H M 1) (a b : A) :
    (deltaCoboundary H M ρ 1 f).1 ![a, b] =
      ρ.act (H.twist a) (f.1 ![b]) + ρ.act (H.twist b) (f.1 ![a]) - f.1 ![H.mul a b] := by
  rw [deltaCoboundary_apply, Fin.sum_univ_two, sum_orderedPair_two]
  have hr0 : Fin.removeNth (0 : Fin 2) ![a, b] = ![b] := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) ![a, b] = ![a] := by ext i; fin_cases i; rfl
  have hi : insertMulTwist H ![a, b] 0 1 (by decide) = ![H.mul a b] := by ext i; fin_cases i; rfl
  rw [hr0, hr1, hi]; simp [HomModule.twistPow_one]

private theorem delta_three_apply {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) (f : HomCochain H M 2) (a b c : A) :
    (deltaCoboundary H M ρ 2 f).1 ![a, b, c] =
      ρ.act (H.twist (H.twist a)) (f.1 ![b, c]) +
        ρ.act (H.twist (H.twist b)) (f.1 ![a, c]) +
        ρ.act (H.twist (H.twist c)) (f.1 ![a, b]) -
        f.1 ![H.mul a b, H.twist c] -
        f.1 ![H.mul a c, H.twist b] -
        f.1 ![H.mul b c, H.twist a] := by
  rw [deltaCoboundary_apply, Fin.sum_univ_three, sum_orderedPair_three]
  have hr0 : Fin.removeNth (0 : Fin 3) ![a, b, c] = ![b, c] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) ![a, b, c] = ![a, c] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) ![a, b, c] = ![a, b] := by ext i; fin_cases i <;> rfl
  have hi01 : insertMulTwist H ![a, b, c] 0 1 (by decide) = ![H.mul a b, H.twist c] := by
    ext i; fin_cases i <;> rfl
  have hi02 : insertMulTwist H ![a, b, c] 0 2 (by decide) = ![H.mul a c, H.twist b] := by
    ext i; fin_cases i <;> rfl
  have hi12 : insertMulTwist H ![a, b, c] 1 2 (by decide) = ![H.mul b c, H.twist a] := by
    ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2, hi01, hi02, hi12]
  simp only [HomModule.twistPow_succ_apply, HomModule.twistPow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  abel

private theorem multilinear_sum_three_zero {n : ℕ}
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin (n + 1) ↦ A) V) (a b c : A) (w : Fin n → A)
    (habc : a + b + c = 0) :
    f (Fin.cons a w) + f (Fin.cons b w) + f (Fin.cons c w) = 0 := by
  have h1 := f.map_update_add (Fin.cons (0 : A) w) 0 a b
  have h2 := f.map_update_add (Fin.cons (0 : A) w) 0 (a + b) c
  have hu : ∀ z : A,
      Function.update (Fin.cons (0 : A) w) 0 z =
        Fin.cons (α := fun _ : Fin (n + 1) ↦ A) z w := by
    intro z; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hu a, hu b, hu (a + b)] at h1
  rw [hu (a + b), hu c, hu (a + b + c), habc] at h2
  rw [← h1, ← h2]
  exact f.map_coord_zero (0 : Fin (n + 1)) rfl

/-- **Theorem 4.2 (degree 1)**: `d^1_ρ ∘ δ^0_ρ = 0`. -/
theorem dCoboundary_comp_deltaCoboundary_one {H : HomAlgebra K A} {M : HomModule K V}
    (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ] (v : HomCochainZero M) :
    dCoboundary H M ρ 1 (deltaZero ρ v) = 0 := by
  ext x
  rw [dCoboundary_apply, Fin.sum_univ_two, sum_orderedPair_two]
  have hr0 : Fin.removeNth (0 : Fin 2) x = ![x 1] := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) x = ![x 0] := by ext i; fin_cases i; rfl
  have hi : insertMulTwist H x 0 1 (by decide) = ![H.mul (x 0) (x 1)] := by ext i; fin_cases i; rfl
  rw [hr0, hr1, hi]
  simp only [ZeroMemClass.coe_zero, zero_apply, HomModule.twistPow_one, deltaZero_apply,
    Matrix.cons_val_zero]
  have hrep := IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ) (x 0) (x 1) v.1
  rw [v.2] at hrep
  rw [hrep]
  abel

omit [AddCommGroup A] in
private theorem removeNth_three (x : Fin 3 → A) :
    Fin.removeNth (0 : Fin 3) x = ![x 1, x 2] ∧
      Fin.removeNth (1 : Fin 3) x = ![x 0, x 2] ∧
      Fin.removeNth (2 : Fin 3) x = ![x 0, x 1] :=
  ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩

private theorem insertMulTwist_three (H : HomAlgebra K A) (x : Fin 3 → A) :
    insertMulTwist H x 0 1 (by decide) = ![H.mul (x 0) (x 1), H.twist (x 2)] ∧
      insertMulTwist H x 0 2 (by decide) = ![H.mul (x 0) (x 2), H.twist (x 1)] ∧
      insertMulTwist H x 1 2 (by decide) = ![H.mul (x 1) (x 2), H.twist (x 0)] :=
  ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩

omit [AddCommGroup A] in
private theorem removeNth_four (x : Fin 4 → A) :
    Fin.removeNth (0 : Fin 4) x = ![x 1, x 2, x 3] ∧
      Fin.removeNth (1 : Fin 4) x = ![x 0, x 2, x 3] ∧
      Fin.removeNth (2 : Fin 4) x = ![x 0, x 1, x 3] ∧
      Fin.removeNth (3 : Fin 4) x = ![x 0, x 1, x 2] :=
  ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl,
   by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩

private theorem insertMulTwist_four (H : HomAlgebra K A) (x : Fin 4 → A) :
    insertMulTwist H x 0 1 (by decide) = ![H.mul (x 0) (x 1), H.twist (x 2), H.twist (x 3)] ∧
      insertMulTwist H x 0 2 (by decide) = ![H.mul (x 0) (x 2), H.twist (x 1), H.twist (x 3)] ∧
      insertMulTwist H x 0 3 (by decide) = ![H.mul (x 0) (x 3), H.twist (x 1), H.twist (x 2)] ∧
      insertMulTwist H x 1 2 (by decide) = ![H.mul (x 1) (x 2), H.twist (x 0), H.twist (x 3)] ∧
      insertMulTwist H x 1 3 (by decide) = ![H.mul (x 1) (x 3), H.twist (x 0), H.twist (x 2)] ∧
      insertMulTwist H x 2 3 (by decide) = ![H.mul (x 2) (x 3), H.twist (x 0), H.twist (x 1)] :=
  ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl,
   by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩

/-- **Theorem 4.2 (degree 2)**: `d^2_ρ ∘ δ^1_ρ = 0` on `1`-Hom-cochains. -/
theorem dCoboundary_comp_deltaCoboundary_two {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {M : HomModule K V} (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ]
    (f : AlphaSkewHomCochain H M 1) :
    dCoboundary H M ρ 2 (deltaCoboundary H M ρ 1 f.1) = 0 := by
  ext x
  rw [dCoboundary_apply, Fin.sum_univ_three, sum_orderedPair_three]
  obtain ⟨hr0, hr1, hr2⟩ := removeNth_three x
  obtain ⟨hi01, hi02, hi12⟩ := insertMulTwist_three H x
  rw [hr0, hr1, hr2, hi01, hi02, hi12]
  repeat rw [delta_two_apply]
  have hf : ∀ y : A, f.1.1 ![H.twist y] = M.twist (f.1.1 ![y]) := by
    intro y
    have hvec : (fun i : Fin 1 ↦ H.twist (![y] i)) = ![H.twist y] := by ext i; fin_cases i; rfl
    rw [← hvec]; exact f.1.2 ![y]
  rw [hf (x 0), hf (x 1), hf (x 2), H.map_mul, H.map_mul, H.map_mul,
    IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ)
      (H.twist (x 0)) (H.twist (x 1)) (f.1.1 ![x 2]),
    IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ)
      (H.twist (x 0)) (H.twist (x 2)) (f.1.1 ![x 1]),
    IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ)
      (H.twist (x 1)) (H.twist (x 2)) (f.1.1 ![x 0])]
  have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) (x 0) (x 1) (x 2)
  rw [homJacobian_def, HomAlgebra.IsCommutative.mul_comm (x 2) (x 0)] at hj
  have hjac := multilinear_sum_three_zero (n := 0) f.1.1
    (H.mul (H.mul (x 0) (x 1)) (H.twist (x 2)))
    (H.mul (H.mul (x 0) (x 2)) (H.twist (x 1)))
    (H.mul (H.mul (x 1) (x 2)) (H.twist (x 0))) ![] (by rw [add_right_comm] at hj; exact hj)
  have hcons : ∀ z : A, Fin.cons z (![] : Fin 0 → A) = ![z] := fun z ↦ by ext i; fin_cases i; rfl
  rw [hcons, hcons, hcons] at hjac
  simp only [ZeroMemClass.coe_zero, zero_apply, HomModule.twistPow_succ_apply,
    HomModule.twistPow_one, map_add, map_sub]
  calc _ = -(f.1.1 ![H.mul (H.mul (x 0) (x 1)) (H.twist (x 2))] +
      f.1.1 ![H.mul (H.mul (x 0) (x 2)) (H.twist (x 1))] +
      f.1.1 ![H.mul (H.mul (x 1) (x 2)) (H.twist (x 0))]) := by abel
    _ = 0 := by rw [hjac, neg_zero]

/-- **Theorem 4.2 (degree 3)**: `d^3_ρ ∘ δ^2_ρ = 0` on skew-symmetric `α`-skew-symmetric
`2`-Hom-cochains. -/
theorem dCoboundary_comp_deltaCoboundary_three {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {M : HomModule K V} (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ]
    (f : AlphaSkewHomCochain H M 2) (hskew : ∀ u v : A, f.1.1 ![u, v] = -f.1.1 ![v, u]) :
    dCoboundary H M ρ 3 (deltaCoboundary H M ρ 2 f.1) = 0 := by
  ext x
  rw [dCoboundary_apply, Fin.sum_univ_four, sum_orderedPair_four]
  obtain ⟨hr0, hr1, hr2, hr3⟩ := removeNth_four x
  obtain ⟨hi01, hi02, hi03, hi12, hi13, hi23⟩ := insertMulTwist_four H x
  rw [hr0, hr1, hr2, hr3, hi01, hi02, hi03, hi12, hi13, hi23]
  repeat rw [delta_three_apply]
  have hf : ∀ y z : A, f.1.1 ![H.twist y, H.twist z] = M.twist (f.1.1 ![y, z]) := by
    intro y z
    have hvec : (fun i : Fin 2 ↦ H.twist (![y, z] i)) = ![H.twist y, H.twist z] := by
      ext i; fin_cases i <;> rfl
    rw [← hvec]
    exact f.1.2 ![y, z]
  have hrep : ∀ a b c d : A,
      ρ.act (H.twist (H.twist (H.mul a b))) (f.1.1 ![H.twist c, H.twist d]) =
        -ρ.act (H.twist (H.twist (H.twist a))) (ρ.act (H.twist (H.twist b)) (f.1.1 ![c, d])) -
          ρ.act (H.twist (H.twist (H.twist b))) (ρ.act (H.twist (H.twist a)) (f.1.1 ![c, d])) := by
    intro a b c d
    rw [hf, H.map_mul, H.map_mul,
      IsHomJacobiJordanRep.mul_twist_apply (H := H) (M := M) (ρ := ρ)]
  rw [hrep (x 0) (x 1) (x 2) (x 3), hrep (x 0) (x 2) (x 1) (x 3), hrep (x 0) (x 3) (x 1) (x 2),
    hrep (x 1) (x 2) (x 0) (x 3), hrep (x 1) (x 3) (x 0) (x 2), hrep (x 2) (x 3) (x 0) (x 1)]
  have hjac : ∀ a b c d : A,
      f.1.1 ![H.mul (H.mul a b) (H.twist c), H.twist (H.twist d)] +
        f.1.1 ![H.mul (H.mul a c) (H.twist b), H.twist (H.twist d)] +
        f.1.1 ![H.mul (H.mul b c) (H.twist a), H.twist (H.twist d)] = 0 := by
    intro a b c d
    have hj := IsHomJacobiJordan.homJacobian_eq_zero (H := H) a b c
    rw [homJacobian_def, HomAlgebra.IsCommutative.mul_comm c a] at hj
    have h := multilinear_sum_three_zero (n := 1) f.1.1
      (H.mul (H.mul a b) (H.twist c)) (H.mul (H.mul a c) (H.twist b))
      (H.mul (H.mul b c) (H.twist a)) ![H.twist (H.twist d)]
      (by rw [add_right_comm] at hj; exact hj)
    have hcons : ∀ z : A, Fin.cons z ![H.twist (H.twist d)] = ![z, H.twist (H.twist d)] :=
      fun z ↦ by ext i; fin_cases i <;> rfl
    rwa [hcons, hcons, hcons] at h
  simp only [← H.map_mul, ZeroMemClass.coe_zero, zero_apply, HomModule.twistPow_succ_apply,
    HomModule.twistPow_one, map_add, map_sub]
  rw [hskew (H.twist (H.mul (x 2) (x 3))) (H.twist (H.mul (x 0) (x 1))),
    hskew (H.twist (H.mul (x 1) (x 3))) (H.twist (H.mul (x 0) (x 2))),
    hskew (H.twist (H.mul (x 1) (x 2))) (H.twist (H.mul (x 0) (x 3)))]
  have h1 := hjac (x 0) (x 1) (x 2) (x 3)
  have h2 := hjac (x 0) (x 1) (x 3) (x 2)
  have h3 := hjac (x 0) (x 2) (x 3) (x 1)
  have h4 := hjac (x 1) (x 2) (x 3) (x 0)
  calc _ = -((f.1.1 ![H.mul (H.mul (x 0) (x 1)) (H.twist (x 2)), H.twist (H.twist (x 3))] +
        f.1.1 ![H.mul (H.mul (x 0) (x 2)) (H.twist (x 1)), H.twist (H.twist (x 3))] +
        f.1.1 ![H.mul (H.mul (x 1) (x 2)) (H.twist (x 0)), H.twist (H.twist (x 3))]) +
      (f.1.1 ![H.mul (H.mul (x 0) (x 1)) (H.twist (x 3)), H.twist (H.twist (x 2))] +
        f.1.1 ![H.mul (H.mul (x 0) (x 3)) (H.twist (x 1)), H.twist (H.twist (x 2))] +
        f.1.1 ![H.mul (H.mul (x 1) (x 3)) (H.twist (x 0)), H.twist (H.twist (x 2))]) +
      (f.1.1 ![H.mul (H.mul (x 0) (x 2)) (H.twist (x 3)), H.twist (H.twist (x 1))] +
        f.1.1 ![H.mul (H.mul (x 0) (x 3)) (H.twist (x 2)), H.twist (H.twist (x 1))] +
        f.1.1 ![H.mul (H.mul (x 2) (x 3)) (H.twist (x 0)), H.twist (H.twist (x 1))]) +
      (f.1.1 ![H.mul (H.mul (x 1) (x 2)) (H.twist (x 3)), H.twist (H.twist (x 0))] +
        f.1.1 ![H.mul (H.mul (x 1) (x 3)) (H.twist (x 2)), H.twist (H.twist (x 0))] +
        f.1.1 ![H.mul (H.mul (x 2) (x 3)) (H.twist (x 1)), H.twist (H.twist (x 0))])) := by
        abel
    _ = 0 := by rw [h1, h2, h3, h4]; simp

omit [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] in
private def thm42CounterAlg : HomAlgebra K (K × K × K × K × K) where
  twist :=
    { toFun := fun x ↦ (-x.1, x.2.1, x.2.2.1, -x.2.2.2.1, x.2.2.2.2)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp [smul_eq_mul] }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            (0, 0, 2 * x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1,
              (x.2.2.1 * y.2.1 + x.2.1 * y.2.2.1) + (x.2.2.2.1 * y.1 + x.1 * y.2.2.2.1))
          map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
          map_smul' := fun _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        ext <;> simp [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] <;> ring }
  map_mul' := fun _ _ ↦ by
    ext <;> simp [LinearMap.coe_mk, AddHom.coe_mk]; ring

omit [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] in
private def thm42CounterMod : HomModule K K where
  twist := -LinearMap.id

omit [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V] in
private def thm42CounterCochain :
    AlphaSkewHomCochain (thm42CounterAlg (K := K)) (thm42CounterMod (K := K)) 2 :=
  ⟨⟨{ toFun := fun v ↦
        (v 0).2.2.2.1 * (v 1).2.2.2.2 + (v 0).2.2.2.2 * (v 1).2.2.2.1
      map_update_add' := fun _ k _ _ ↦ by
        fin_cases k <;> simp only [Function.update_self, Function.update_of_ne, Fin.zero_eta,
          Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Prod.snd_add,
          Prod.fst_add] <;> ring
      map_update_smul' := fun _ k _ _ ↦ by
        fin_cases k <;> simp only [Function.update_self, Function.update_of_ne, Fin.zero_eta,
          Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Prod.smul_snd,
          Prod.smul_fst, smul_eq_mul, RingHom.id_apply] <;> ring },
    fun _ ↦ by
      simp only [thm42CounterMod, thm42CounterAlg, MultilinearMap.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
      ring⟩,
    fun i j hij _ ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [ne_eq, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          not_false_eq_true, Function.update_self, Function.update_of_ne, thm42CounterAlg,
          MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hij ⊢
      · contradiction
      · ring
      · ring
      · contradiction⟩

/-- **Counterexample to Theorem 4.2 in degree 3 without skew-symmetry**: on a `5`-dimensional
regular Hom-Jacobi-Jordan algebra `K⁵` over any field with `(2 : K) ≠ 0` (`α^2 = id`), there
exists `f ∈ A^2_{α,-id}(A, K)` such that `d^3_0 (δ^2_0 f) ≠ 0` (`README.md#formalization-notes`,
Item 4). -/
theorem theorem42_degree3_counterexample [NeZero (2 : K)] :
    ∃ (H : HomAlgebra K (K × K × K × K × K)) (_ : IsHomJacobiJordan H) (_ : IsRegular H)
      (M : HomModule K K) (ρ : HomAlgebra.LeftAction H M) (_ : IsHomJacobiJordanRep H M ρ)
      (f : AlphaSkewHomCochain H M 2),
      dCoboundary H M ρ 3 (deltaCoboundary H M ρ 2 f.1) ≠ 0 := by
  have hH : IsHomJacobiJordan (thm42CounterAlg (K := K)) :=
    { mul_comm := fun _ _ ↦ by
        ext <;> simp [thm42CounterAlg, LinearMap.coe_mk, AddHom.coe_mk] <;> ring
      hom_jacobi := fun _ _ _ ↦ by
        ext <;> simp [homJacobian_def, thm42CounterAlg, LinearMap.coe_mk, AddHom.coe_mk]; ring }
  have hreg : IsRegular (thm42CounterAlg (K := K)) :=
    ⟨fun x y h ↦ by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun z : K × K × K × K × K ↦ z.2.1) h
        have h3 := congrArg (fun z : K × K × K × K × K ↦ z.2.2.1) h
        have h4 := congrArg (fun z : K × K × K × K × K ↦ z.2.2.2.1) h
        have h5 := congrArg (fun z : K × K × K × K × K ↦ z.2.2.2.2) h
        dsimp [thm42CounterAlg] at h1 h2 h3 h4 h5
        ext
        · exact neg_injective h1
        · exact h2
        · exact h3
        · exact neg_injective h4
        · exact h5,
      fun y ↦ ⟨(-y.1, y.2.1, y.2.2.1, -y.2.2.2.1, y.2.2.2.2),
        by ext <;> simp [thm42CounterAlg]⟩⟩
  refine ⟨thm42CounterAlg (K := K), hH, hreg, thm42CounterMod (K := K),
    trivialRep (thm42CounterAlg (K := K)) (thm42CounterMod (K := K)), inferInstance,
    thm42CounterCochain (K := K), fun heq ↦ ?_⟩
  let x : Fin 4 → K × K × K × K × K
    | 0 => (1, 0, 0, 0, 0)
    | 1 => (1, 0, 0, 0, 0)
    | 2 => (0, 1, 0, 0, 0)
    | 3 => (0, 0, 0, 1, 0)
  have hx0 : x 0 = (1, 0, 0, 0, 0) := rfl
  have hx2 : x 2 = (0, 1, 0, 0, 0) := rfl
  have hx3 : x 3 = (0, 0, 0, 1, 0) := rfl
  have ht1 : (thm42CounterAlg (K := K)).twist (1, 0, 0, 0, 0) = (-1, 0, 0, 0, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have ht2 : (thm42CounterAlg (K := K)).twist (0, 1, 0, 0, 0) = (0, 1, 0, 0, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have ht4 : (thm42CounterAlg (K := K)).twist (0, 0, 0, 1, 0) = (0, 0, 0, -1, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm11 : (thm42CounterAlg (K := K)).mul (1, 0, 0, 0, 0) (1, 0, 0, 0, 0) = (0, 0, 2, 0, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm12 : (thm42CounterAlg (K := K)).mul (1, 0, 0, 0, 0) (0, 1, 0, 0, 0) = (0, 0, 0, 1, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm14 : (thm42CounterAlg (K := K)).mul (1, 0, 0, 0, 0) (0, 0, 0, 1, 0) = (0, 0, 0, 0, 1) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm24 : (thm42CounterAlg (K := K)).mul (0, 1, 0, 0, 0) (0, 0, 0, 1, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have ht_m11 : (thm42CounterAlg (K := K)).twist (0, 0, 2, 0, 0) = (0, 0, 2, 0, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have ht_m14 : (thm42CounterAlg (K := K)).twist (0, 0, 0, 0, 1) = (0, 0, 0, 0, 1) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m11_t2 :
      (thm42CounterAlg (K := K)).mul (0, 0, 2, 0, 0) (0, 1, 0, 0, 0) = (0, 0, 0, 0, 2) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m11_t4 : (thm42CounterAlg (K := K)).mul (0, 0, 2, 0, 0) (0, 0, 0, -1, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_t2_t4 : (thm42CounterAlg (K := K)).mul (0, 1, 0, 0, 0) (0, 0, 0, -1, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m12_t1 :
      (thm42CounterAlg (K := K)).mul (0, 0, 0, 1, 0) (-1, 0, 0, 0, 0) = (0, 0, 0, 0, -1) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m12_t4 : (thm42CounterAlg (K := K)).mul (0, 0, 0, 1, 0) (0, 0, 0, -1, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_t1_t4 :
      (thm42CounterAlg (K := K)).mul (-1, 0, 0, 0, 0) (0, 0, 0, -1, 0) = (0, 0, 0, 0, 1) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m14_t1 : (thm42CounterAlg (K := K)).mul (0, 0, 0, 0, 1) (-1, 0, 0, 0, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m14_t2 : (thm42CounterAlg (K := K)).mul (0, 0, 0, 0, 1) (0, 1, 0, 0, 0) = 0 := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_t1_t2 :
      (thm42CounterAlg (K := K)).mul (-1, 0, 0, 0, 0) (0, 1, 0, 0, 0) = (0, 0, 0, -1, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have hm_m24_t1 : (thm42CounterAlg (K := K)).mul 0 (-1, 0, 0, 0, 0) = 0 := by simp
  have hm_t1_t1 :
      (thm42CounterAlg (K := K)).mul (-1, 0, 0, 0, 0) (-1, 0, 0, 0, 0) = (0, 0, 2, 0, 0) := by
    dsimp [thm42CounterAlg]; norm_num
  have ht_0 : (thm42CounterAlg (K := K)).twist 0 = 0 := by simp
  have hf : ∀ p q : K × K × K × K × K,
      (thm42CounterCochain (K := K)).1.1 ![p, q] =
        p.2.2.2.1 * q.2.2.2.2 + p.2.2.2.2 * q.2.2.2.1 := fun _ _ ↦ rfl
  have hval := DFunLike.congr_fun (congrArg Subtype.val heq) x
  rw [dCoboundary_apply, Fin.sum_univ_four, sum_orderedPair_four] at hval
  obtain ⟨hr0, hr1, hr2, hr3⟩ := removeNth_four x
  obtain ⟨hi01, hi02, hi03, hi12, hi13, hi23⟩ := insertMulTwist_four thm42CounterAlg x
  rw [hr0, hr1, hr2, hr3, hi01, hi02, hi03, hi12, hi13, hi23] at hval
  rw [delta_three_apply, delta_three_apply, delta_three_apply,
    delta_three_apply, delta_three_apply, delta_three_apply] at hval
  simp only [ZeroMemClass.coe_zero, zero_apply, trivialRep_apply] at hval
  rw [delta_three_apply] at hval
  simp only [trivialRep_apply] at hval
  rw [hx0, hx2, hx3] at hval
  simp only [hm11, hm12, hm14, hm24, ht1, ht2, ht4, ht_m11, ht_m14, ht_0,
    hm_m11_t2, hm_m11_t4, hm_t2_t4, hm_m12_t1, hm_m12_t4, hm_t1_t4,
    hm_m14_t1, hm_m14_t2, hm_t1_t2, hm_m24_t1, hm_t1_t1, hf] at hval
  ring_nf at hval
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero] at hval
  have h4 : (4 : K) = (2 : K) * (2 : K) := by norm_num
  rw [h4, mul_self_eq_zero] at hval
  exact NeZero.ne (2 : K) hval

/-- **Theorem 4.2 (degrees 1 and 2)**: `d^2_ρ ∘ δ^1_ρ = 0` on `1`-Hom-cochains (together with
`d^1_ρ ∘ δ^0_ρ = 0` in `dCoboundary_comp_deltaCoboundary_one`). -/
theorem dCoboundary_comp_deltaCoboundary {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {M : HomModule K V} (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ]
    (f : AlphaSkewHomCochain H M 1) :
    dCoboundary H M ρ 2 (deltaCoboundary H M ρ 1 f.1) = 0 :=
  dCoboundary_comp_deltaCoboundary_two ρ f

/-- The `n`-cocycle submodule `Z^n_{α,φ}(A, V) = ker d^n_ρ` (for `n ≥ 1`). -/
def HomCocycle (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) : Submodule K (HomCochain H M n) :=
  LinearMap.ker (dCoboundaryLinearMap H M ρ n)

/-- Membership characterization for `HomCocycle`. -/
@[simp, grind =]
theorem mem_homCocycle_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) (f : HomCochain H M n) :
    f ∈ HomCocycle H M ρ n ↔ dCoboundary H M ρ n f = 0 :=
  Iff.rfl

/-- The `n`-coboundary submodule `B^n_{α,φ}(A, V)` (`range δ^0_ρ` for `n = 1`, `range δ^{n-1}_ρ`
on `AlphaSkewHomCochain` for `n ≥ 2`). -/
noncomputable def HomCoboundary (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) : (n : ℕ) → Submodule K (HomCochain H M n)
  | 0 => ⊥
  | 1 => LinearMap.range (deltaZeroLinearMap ρ)
  | n + 2 => LinearMap.range (deltaCoboundaryLinearMap H M ρ (n + 1))

/-- Every `n`-coboundary (`1 ≤ n ≤ 2`) is an `n`-cocycle (`B^n ≤ Z^n`). -/
theorem homCoboundary_le_homCocycle {H : HomAlgebra K A} [IsHomJacobiJordan H]
    {M : HomModule K V} (ρ : HomAlgebra.LeftAction H M) [IsHomJacobiJordanRep H M ρ]
    (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    HomCoboundary H M ρ n ≤ HomCocycle H M ρ n := by
  rcases n with _ | _ | _ | _
  · omega
  · rintro _ ⟨v, rfl⟩; exact dCoboundary_comp_deltaCoboundary_one ρ v
  · rintro _ ⟨f, rfl⟩; exact dCoboundary_comp_deltaCoboundary_two ρ f
  · omega

/-- The `n`-th zigzag cohomology space `H^n_{α,φ}(A, V) = Z^n_{α,φ}(A, V) / B^n_{α,φ}(A, V)`. -/
abbrev ZigzagCohomology (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (n : ℕ) : Type _ :=
  (HomCocycle H M ρ n) ⧸ ((HomCoboundary H M ρ n).comap (HomCocycle H M ρ n).subtype)

/-- The degree-`0` cocycle submodule `Z^0_{α,φ}(A, V) = {v ∈ V | φ(v) = v ∧ ∀ x, ρ(x)(v) = 0}`. -/
def HomCocycleZero (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) : Submodule K V where
  carrier := {v : V | M.twist v = v ∧ ∀ x : A, ρ.act x v = 0}
  zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], fun x ↦ by simp [hu.2 x, hv.2 x]⟩
  smul_mem' r {v} hv := ⟨by simp [hv.1], fun x ↦ by simp [hv.2 x]⟩

/-- The degree-`0` zigzag cohomology space `H^0_{α,φ}(A, V) = Z^0_{α,φ}(A, V)`. -/
abbrev ZigzagCohomologyZero (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) : Type _ :=
  HomCocycleZero H M ρ

end Cohomology

/-! ### Low-Degree Cohomology and Examples -/

section LowDegree

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Characterization of degree-`0` cocycles `Z^0_{α,φ}(A, V)`. -/
@[simp, grind =]
theorem mem_homCocycleZero_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (v : V) :
    v ∈ HomCocycleZero H M ρ ↔ M.twist v = v ∧ ∀ x : A, ρ.act x v = 0 :=
  Iff.rfl

/-- Degree-`0` cohomology with coefficients in the adjoint representation equals the
Hom-annihilator `homAnn H`. -/
theorem homCocycleZero_adjoint_eq_homAnn (H : HomAlgebra K A) :
    HomCocycleZero H H.toHomModule (adjointRep H) = homAnn H := by
  ext b; simp [mem_homCocycleZero_iff, mem_homAnn_iff]

/-- Characterization of `1`-cocycles `Z^1_{α,φ}(A, V)` as `α`-antiderivations:
`f(x_1 * x_2) = -ρ(α(x_1))(f(x_2)) - ρ(α(x_2))(f(x_1))`. -/
theorem mem_homCocycleOne_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (f : HomCochain H M 1) :
    f ∈ HomCocycle H M ρ 1 ↔
      ∀ x₁ x₂ : A, f.1 ![H.mul x₁ x₂] =
        -ρ.act (H.twist x₁) (f.1 ![x₂]) - ρ.act (H.twist x₂) (f.1 ![x₁]) := by
  rw [mem_homCocycle_iff, Subtype.ext_iff, MultilinearMap.ext_iff]
  constructor
  · intro hf x₁ x₂
    have h0 := hf ![x₁, x₂]
    rw [dCoboundary_apply, Fin.sum_univ_two, sum_orderedPair_two] at h0
    have hr0 : Fin.removeNth (0 : Fin 2) ![x₁, x₂] = ![x₂] := by ext i; fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) ![x₁, x₂] = ![x₁] := by ext i; fin_cases i; rfl
    have hi : insertMulTwist H ![x₁, x₂] 0 1 (by decide) = ![H.mul x₁ x₂] := by
      ext i; fin_cases i; rfl
    rw [hr0, hr1, hi] at h0
    simp only [ZeroMemClass.coe_zero, zero_apply, HomModule.twistPow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    calc f.1 ![H.mul x₁ x₂]
        = (ρ.act (H.twist x₁) (f.1 ![x₂]) + ρ.act (H.twist x₂) (f.1 ![x₁]) +
            f.1 ![H.mul x₁ x₂]) -
          ρ.act (H.twist x₁) (f.1 ![x₂]) - ρ.act (H.twist x₂) (f.1 ![x₁]) := by abel
      _ = 0 - ρ.act (H.twist x₁) (f.1 ![x₂]) - ρ.act (H.twist x₂) (f.1 ![x₁]) := by rw [h0]
      _ = -ρ.act (H.twist x₁) (f.1 ![x₂]) - ρ.act (H.twist x₂) (f.1 ![x₁]) := by abel
  · intro h x
    rw [dCoboundary_apply, Fin.sum_univ_two, sum_orderedPair_two]
    have hr0 : Fin.removeNth (0 : Fin 2) x = ![x 1] := by ext i; fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) x = ![x 0] := by ext i; fin_cases i; rfl
    have hi : insertMulTwist H x 0 1 (by decide) = ![H.mul (x 0) (x 1)] := by
      ext i; fin_cases i; rfl
    rw [hr0, hr1, hi]
    simp only [ZeroMemClass.coe_zero, zero_apply, HomModule.twistPow_one, h (x 0) (x 1)]
    abel

/-- Characterization of `1`-coboundaries `B^1_{α,φ}(A, V)` as inner `α`-antiderivations:
`∃ m ∈ V, φ(m) = m ∧ ∀ x, f(x) = ρ(x)(m)`. -/
theorem mem_homCoboundaryOne_iff (H : HomAlgebra K A) (M : HomModule K V)
    (ρ : HomAlgebra.LeftAction H M) (f : HomCochain H M 1) :
    f ∈ HomCoboundary H M ρ 1 ↔
      ∃ m : V, M.twist m = m ∧ ∀ x : A, f.1 ![x] = ρ.act x m := by
  simp only [HomCoboundary, LinearMap.mem_range, Subtype.ext_iff, MultilinearMap.ext_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    refine ⟨m, hm, fun x ↦ ?_⟩
    calc f.1 ![x] = (deltaZeroLinearMap ρ ⟨m, hm⟩).1 ![x] := (h ![x]).symm
      _ = ρ.act x m := by simp [deltaZeroLinearMap]
  · rintro ⟨m, hm, h⟩
    refine ⟨⟨m, hm⟩, fun x ↦ ?_⟩
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx]
    calc (deltaZeroLinearMap ρ ⟨m, hm⟩).1 ![x 0] = ρ.act (x 0) m := by simp [deltaZeroLinearMap]
      _ = f.1 ![x 0] := (h (x 0)).symm

private theorem multilinear_one_fin2
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ (Fin 2 → K)) V)
    (x : Fin 1 → Fin 2 → K) :
    f x = (x 0 0) • f ![![1, 0]] + (x 0 1) • f ![![0, 1]] := by
  have hx : x = Function.update ![![1, 0]] 0 ((x 0 0) • ![1, 0] + (x 0 1) • ![0, 1]) := by
    ext i j; fin_cases i; fin_cases j <;> simp
  have u1 : Function.update (![![1, 0]] : Fin 1 → Fin 2 → K) 0 ![1, 0] = ![![1, 0]] := by
    ext i; fin_cases i; rfl
  have u2 : Function.update (![![1, 0]] : Fin 1 → Fin 2 → K) 0 ![0, 1] = ![![0, 1]] := by
    ext i; fin_cases i; rfl
  conv_lhs => rw [hx]
  rw [f.map_update_add, f.map_update_smul, f.map_update_smul, u1, u2]
  simp only [RingHom.id_apply]

private theorem multilinear_one_fin3
    (f : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ (Fin 3 → K)) V)
    (x : Fin 1 → Fin 3 → K) :
    f x = (x 0 0) • f ![![1, 0, 0]] + (x 0 1) • f ![![0, 1, 0]] + (x 0 2) • f ![![0, 0, 1]] := by
  have hx : x = Function.update ![![1, 0, 0]] 0
      (((x 0 0) • ![1, 0, 0] + (x 0 1) • ![0, 1, 0]) + (x 0 2) • ![0, 0, 1]) := by
    ext i j; fin_cases i; fin_cases j <;> simp
  have u0 : Function.update (![![1, 0, 0]] : Fin 1 → Fin 3 → K) 0 ![1, 0, 0] = ![![1, 0, 0]] := by
    ext i; fin_cases i; rfl
  have u1 : Function.update (![![1, 0, 0]] : Fin 1 → Fin 3 → K) 0 ![0, 1, 0] = ![![0, 1, 0]] := by
    ext i; fin_cases i; rfl
  have u2 : Function.update (![![1, 0, 0]] : Fin 1 → Fin 3 → K) 0 ![0, 0, 1] = ![![0, 0, 1]] := by
    ext i; fin_cases i; rfl
  conv_lhs => rw [hx]
  rw [f.map_update_add, f.map_update_add, f.map_update_smul, f.map_update_smul,
    f.map_update_smul, u0, u1, u2]
  simp only [RingHom.id_apply]

variable (K) in
/-- The 2-dimensional Hom-Jacobi-Jordan algebra on `Fin 2 → K` with `α(e₁) = e₁ + e₂`,
`α(e₂) = e₂`, and `e₁ * e₁ = e₂`. -/
def example44Alg : HomAlgebra K (Fin 2 → K) where
  twist :=
    { toFun := fun x ↦ ![x 0, x 0 + x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_mul' x y := by ext i; fin_cases i <;> simp

/-- `example44Alg K` is a Hom-Jacobi-Jordan algebra. -/
theorem example44Alg_isHomJacobiJordan : IsHomJacobiJordan (example44Alg K) where
  mul_comm x y := by ext i; fin_cases i <;> simp [example44Alg, mul_comm]
  hom_jacobi x y z := by ext i; fin_cases i <;> simp [homJacobian_def, example44Alg]

variable (K) in
/-- The basis `1`-cochain `(1, 0)` on `example44Alg K` with trivial coefficients `K`. -/
def example44Part1Gen : HomCochain (example44Alg K) (HomModule.id K K) 1 :=
  cochainOfLinearMap (example44Alg K) (HomModule.id K K)
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl)

private theorem example44Part1Gen_apply (x : Fin 1 → Fin 2 → K) :
    (example44Part1Gen K).1 x = x 0 0 := rfl

/-- **Erratum for Example 4.4(1)**: `Z^1_{α,id}(A, K)` is 1-dimensional spanned by `(1, 0)`. -/
theorem example44_part1_cocycle_eq :
    HomCocycle (example44Alg K) (HomModule.id K K)
      (trivialRep (example44Alg K) (HomModule.id K K)) 1 =
      Submodule.span K {example44Part1Gen K} := by
  ext f
  rw [Submodule.mem_span_singleton]
  constructor
  · intro _
    have hf := f.2 ![![1, 0]]
    have htw : (fun i : Fin 1 ↦ (example44Alg K).twist ((![![1, 0]] : Fin 1 → Fin 2 → K) i)) =
        ![![1, 1]] := by ext i j; fin_cases i; fin_cases j <;> simp [example44Alg]
    rw [htw] at hf
    have hlin := multilinear_one_fin2 f.1 ![![1, 1]]
    rw [hf] at hlin
    simp only [HomModule.id_twist, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hlin
    have he2 : f.1 ![![0, 1]] = 0 := by
      calc f.1 ![![0, 1]] = (f.1 ![![1, 0]] + f.1 ![![0, 1]]) - f.1 ![![1, 0]] := by ring
        _ = f.1 ![![1, 0]] - f.1 ![![1, 0]] := by rw [← hlin]
        _ = 0 := sub_self _
    refine ⟨f.1 ![![1, 0]], ?_⟩
    ext x
    simp only [Submodule.coe_smul, smul_apply]
    rw [example44Part1Gen_apply, multilinear_one_fin2 f.1 x, he2]
    simp [smul_eq_mul, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [mem_homCocycleOne_iff]
    intro x₁ x₂
    simp only [Submodule.coe_smul, smul_apply, example44Part1Gen_apply]
    simp [example44Alg]

/-- **Erratum for Example 4.4(1)**: `B^1_{α,id}(A, K) = ⊥` (refuting the paper's claim that
`B^1_{α,id}(A, K)` is spanned by `(1, 0)` and `Z^1_{α,id}(A, K) = {0}`). -/
theorem example44_part1_coboundary_eq_bot :
    HomCoboundary (example44Alg K) (HomModule.id K K)
      (trivialRep (example44Alg K) (HomModule.id K K)) 1 = ⊥ := by
  ext f
  rw [mem_homCoboundaryOne_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨m, _, h⟩
    ext x
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx, h (x 0)]; simp
  · rintro rfl
    exact ⟨0, rfl, fun _ ↦ by simp⟩

variable (K) in
/-- The basis `1`-cochain `e₁ ↦ e₂, e₂ ↦ 0` on `example44Alg K` with adjoint coefficients. -/
def example44Part2Gen : HomCochain (example44Alg K) (example44Alg K).toHomModule 1 :=
  cochainOfLinearMap (example44Alg K) (example44Alg K).toHomModule
    { toFun := fun x ↦ ![0, x 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    (fun x ↦ by ext i; fin_cases i <;> simp [example44Alg])

private theorem example44Part2Gen_apply (x : Fin 1 → Fin 2 → K) :
    (example44Part2Gen K).1 x = ![0, x 0 0] := rfl

/-- **Example 4.4(2)**: when `3 ≠ 0` in `K`, `Z^1_{α,α}(A, A)` is 1-dimensional spanned by
`e₁ ↦ e₂, e₂ ↦ 0`. -/
theorem example44_part2_cocycle_eq [NeZero (3 : K)] :
    HomCocycle (example44Alg K) (example44Alg K).toHomModule
      (adjointRep (example44Alg K)) 1 =
      Submodule.span K {example44Part2Gen K} := by
  ext f
  rw [Submodule.mem_span_singleton, mem_homCocycleOne_iff]
  constructor
  · intro hcoc
    have htw2 := f.2 ![![0, 1]]
    have htw2_arg : (fun i : Fin 1 ↦ (example44Alg K).twist ((![![0, 1]] : Fin 1 → Fin 2 → K) i)) =
        ![![0, 1]] := by ext i j; fin_cases i; fin_cases j <;> simp [example44Alg]
    rw [htw2_arg] at htw2
    have hc0 : f.1 ![![0, 1]] 0 = 0 := by
      have := congrFun htw2 1
      simp only [example44Alg, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero] at this
      calc f.1 ![![0, 1]] 0 = (f.1 ![![0, 1]] 0 + f.1 ![![0, 1]] 1) - f.1 ![![0, 1]] 1 := by ring
        _ = f.1 ![![0, 1]] 1 - f.1 ![![0, 1]] 1 := by rw [← this]
        _ = 0 := sub_self _
    have htw1 := f.2 ![![1, 0]]
    have htw1_arg : (fun i : Fin 1 ↦ (example44Alg K).twist ((![![1, 0]] : Fin 1 → Fin 2 → K) i)) =
        ![![1, 1]] := by ext i j; fin_cases i; fin_cases j <;> simp [example44Alg]
    rw [htw1_arg, multilinear_one_fin2 f.1 ![![1, 1]]] at htw1
    have hda : f.1 ![![0, 1]] 1 = f.1 ![![1, 0]] 0 := by
      have := congrFun htw1 1
      simp only [example44Alg, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_smul] at this
      calc f.1 ![![0, 1]] 1 = (f.1 ![![1, 0]] 1 + f.1 ![![0, 1]] 1) - f.1 ![![1, 0]] 1 := by ring
        _ = (f.1 ![![1, 0]] 0 + f.1 ![![1, 0]] 1) - f.1 ![![1, 0]] 1 := by rw [← this]
        _ = f.1 ![![1, 0]] 0 := by ring
    have hc11 := hcoc ![1, 0] ![1, 0]
    have hmul11 : (example44Alg K).mul ![1, 0] ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [example44Alg]
    rw [hmul11] at hc11
    have h3a : (3 : K) * f.1 ![![1, 0]] 0 = 0 := by
      have := congrFun hc11 1
      simp only [adjointRep_apply, example44Alg, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.neg_apply, hda] at this
      calc (3 : K) * f.1 ![![1, 0]] 0 =
            f.1 ![![1, 0]] 0 - (-(1 * f.1 ![![1, 0]] 0) - 1 * f.1 ![![1, 0]] 0) := by ring
        _ = 0 := sub_eq_zero.mpr this
    have ha0 : f.1 ![![1, 0]] 0 = 0 := (mul_eq_zero.mp h3a).resolve_left (NeZero.ne 3)
    have he2_zero : f.1 ![![0, 1]] = 0 := by
      ext j; fin_cases j <;> simp [hc0, hda.trans ha0]
    refine ⟨f.1 ![![1, 0]] 1, ?_⟩
    ext x j
    simp only [Submodule.coe_smul, smul_apply, Pi.smul_apply]
    rw [example44Part2Gen_apply, multilinear_one_fin2 f.1 x, he2_zero]
    fin_cases j <;> simp [ha0, mul_comm]
  · rintro ⟨c, rfl⟩ x₁ x₂
    ext j
    simp only [Submodule.coe_smul, smul_apply, Pi.smul_apply]
    fin_cases j <;> simp [example44Part2Gen_apply, example44Alg]

/-- **Example 4.4(2)**: `B^1_{α,α}(A, A) = ⊥`. -/
theorem example44_part2_coboundary_eq_bot :
    HomCoboundary (example44Alg K) (example44Alg K).toHomModule
      (adjointRep (example44Alg K)) 1 = ⊥ := by
  ext f
  rw [mem_homCoboundaryOne_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨m, hm, h⟩
    have hm0 : m 0 = 0 := by
      have := congrFun hm 1
      simp only [example44Alg, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero] at this
      calc m 0 = (m 0 + m 1) - m 1 := by ring
        _ = m 1 - m 1 := by rw [this]
        _ = 0 := sub_self _
    ext x j
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx, h (x 0)]
    fin_cases j <;> simp [adjointRep_apply, example44Alg, hm0]
  · rintro rfl
    exact ⟨0, by simp, fun _ ↦ by simp⟩

/-- Characterization of `1`-cocycles on the valid 3D Hom-Jacobi-Jordan algebra `validExample3D K`:
`f` is determined by three free parameters `(a₀, a₁, c₂)` via
`f(x) = (a₀ x₀, a₁ x₀ - 2 a₀ x₁, c₂ x₂)`. -/
theorem validExample3D_cocycleOne_iff
    (f : HomCochain (validExample3D K) (validExample3D K).toHomModule 1) :
    f ∈ HomCocycle (validExample3D K) (validExample3D K).toHomModule
      (adjointRep (validExample3D K)) 1 ↔
      ∃ a₀ a₁ c₂ : K, ∀ x : Fin 3 → K,
        f.1 ![x] = ![a₀ * x 0, a₁ * x 0 - 2 * a₀ * x 1, c₂ * x 2] := by
  have htw_ex : ∀ v : Fin 3 → K, (validExample3D K).twist v = ![v 0, v 1, 2 * v 2] := fun _ ↦ rfl
  have hmul_ex : ∀ u v : Fin 3 → K, (validExample3D K).mul u v = ![0, u 0 * v 0, 0] :=
    fun _ _ ↦ rfl
  rw [mem_homCocycleOne_iff]
  constructor
  · intro hcoc
    have htw0 := f.2 ![![1, 0, 0]]
    have htw0_arg : (fun i : Fin 1 ↦
        (validExample3D K).twist ((![![1, 0, 0]] : Fin 1 → Fin 3 → K) i)) =
        ![![1, 0, 0]] := by ext i j; fin_cases i; fin_cases j <;> simp [htw_ex]
    rw [htw0_arg] at htw0
    have ha2 : f.1 ![![1, 0, 0]] 2 = 0 := by
      have := congrFun htw0 2
      simp only [htw_ex, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
      calc f.1 ![![1, 0, 0]] 2 = 2 * f.1 ![![1, 0, 0]] 2 - f.1 ![![1, 0, 0]] 2 := by ring
        _ = f.1 ![![1, 0, 0]] 2 - f.1 ![![1, 0, 0]] 2 := by rw [← this]
        _ = 0 := sub_self _
    have htw2 := f.2 ![![0, 0, 1]]
    have htw2_arg : (fun i : Fin 1 ↦
        (validExample3D K).twist ((![![0, 0, 1]] : Fin 1 → Fin 3 → K) i)) =
        ![![0, 0, 2]] := by ext i j; fin_cases i; fin_cases j <;> simp [htw_ex]
    rw [htw2_arg, multilinear_one_fin3 f.1 ![![0, 0, 2]]] at htw2
    have hc0 : f.1 ![![0, 0, 1]] 0 = 0 := by
      have := congrFun htw2 0
      simp only [htw_ex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      calc f.1 ![![0, 0, 1]] 0 = 2 * f.1 ![![0, 0, 1]] 0 - f.1 ![![0, 0, 1]] 0 := by ring
        _ = (0 * f.1 ![![1, 0, 0]] 0 + 0 * f.1 ![![0, 1, 0]] 0 + 2 * f.1 ![![0, 0, 1]] 0) -
            f.1 ![![0, 0, 1]] 0 := by ring
        _ = f.1 ![![0, 0, 1]] 0 - f.1 ![![0, 0, 1]] 0 := by rw [this]
        _ = 0 := sub_self _
    have hc1 : f.1 ![![0, 0, 1]] 1 = 0 := by
      have := congrFun htw2 1
      simp only [htw_ex, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      calc f.1 ![![0, 0, 1]] 1 = 2 * f.1 ![![0, 0, 1]] 1 - f.1 ![![0, 0, 1]] 1 := by ring
        _ = (0 * f.1 ![![1, 0, 0]] 1 + 0 * f.1 ![![0, 1, 0]] 1 + 2 * f.1 ![![0, 0, 1]] 1) -
            f.1 ![![0, 0, 1]] 1 := by ring
        _ = f.1 ![![0, 0, 1]] 1 - f.1 ![![0, 0, 1]] 1 := by rw [this]
        _ = 0 := sub_self _
    have hc00 := hcoc ![1, 0, 0] ![1, 0, 0]
    have hmul00 : (validExample3D K).mul ![1, 0, 0] ![1, 0, 0] = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [hmul_ex]
    rw [hmul00] at hc00
    have hb0 : f.1 ![![0, 1, 0]] 0 = 0 := by
      simpa [adjointRep_apply, htw_ex, hmul_ex] using congrFun hc00 0
    have hb1 : f.1 ![![0, 1, 0]] 1 = -(2 * f.1 ![![1, 0, 0]] 0) := by
      have := congrFun hc00 1
      simp only [adjointRep_apply, htw_ex, hmul_ex, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.sub_apply, Pi.neg_apply] at this
      rw [this]; ring
    have hb2 : f.1 ![![0, 1, 0]] 2 = 0 := by
      simpa [adjointRep_apply, htw_ex, hmul_ex] using congrFun hc00 2
    refine ⟨f.1 ![![1, 0, 0]] 0, f.1 ![![1, 0, 0]] 1, f.1 ![![0, 0, 1]] 2, fun x ↦ ?_⟩
    rw [multilinear_one_fin3 f.1 ![x]]
    ext j; fin_cases j <;> simp [ha2, hb0, hb1, hb2, hc0, hc1] <;> ring
  · rintro ⟨a₀, a₁, c₂, hf⟩ x₁ x₂
    rw [hf ((validExample3D K).mul x₁ x₂), hf x₁, hf x₂]
    ext j; fin_cases j <;> simp [adjointRep_apply, htw_ex, hmul_ex]; ring

/-- Characterization of `1`-coboundaries on `validExample3D K`:
`f` is an inner `α`-antiderivation iff `∃ a₁, ∀ x, f(x) = (0, a₁ x₀, 0)`. -/
theorem validExample3D_coboundaryOne_iff
    (f : HomCochain (validExample3D K) (validExample3D K).toHomModule 1) :
    f ∈ HomCoboundary (validExample3D K) (validExample3D K).toHomModule
      (adjointRep (validExample3D K)) 1 ↔
      ∃ a₁ : K, ∀ x : Fin 3 → K, f.1 ![x] = ![0, a₁ * x 0, 0] := by
  have htw_ex : ∀ v : Fin 3 → K, (validExample3D K).twist v = ![v 0, v 1, 2 * v 2] := fun _ ↦ rfl
  have hmul_ex : ∀ u v : Fin 3 → K, (validExample3D K).mul u v = ![0, u 0 * v 0, 0] :=
    fun _ _ ↦ rfl
  rw [mem_homCoboundaryOne_iff]
  constructor
  · rintro ⟨m, _, h⟩
    refine ⟨m 0, fun x ↦ ?_⟩
    rw [h x]
    ext j; fin_cases j <;> simp [adjointRep_apply, hmul_ex, mul_comm]
  · rintro ⟨a₁, h⟩
    refine ⟨![a₁, 0, 0], ?_, fun x ↦ ?_⟩
    · ext j; fin_cases j <;> simp [htw_ex]
    · rw [h x]
      ext j; fin_cases j <;> simp [adjointRep_apply, hmul_ex, mul_comm]

/-- On `validExample3D K`, `B^1_{α,α}(A, A) < Z^1_{α,α}(A, A)`, so `H^1` is non-trivial. -/
theorem validExample3D_coboundaryOne_lt_cocycleOne :
    HomCoboundary (validExample3D K) (validExample3D K).toHomModule
      (adjointRep (validExample3D K)) 1 <
      HomCocycle (validExample3D K) (validExample3D K).toHomModule
        (adjointRep (validExample3D K)) 1 := by
  have htw_ex : ∀ v : Fin 3 → K, (validExample3D K).twist v = ![v 0, v 1, 2 * v 2] := fun _ ↦ rfl
  have : IsHomJacobiJordan (validExample3D K) := validExample3D_isHomJacobiJordan K
  rw [lt_iff_le_and_ne]
  refine ⟨homCoboundary_le_homCocycle _ 1 (le_refl 1) (by decide), ?_⟩
  intro heq
  let f₀ : HomCochain (validExample3D K) (validExample3D K).toHomModule 1 :=
    cochainOfLinearMap (validExample3D K) (validExample3D K).toHomModule
      { toFun := fun x ↦ ![0, 0, x 2]
        map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
        map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp }
      (fun x ↦ by ext j; fin_cases j <;> simp [htw_ex])
  have hf₀_coc : f₀ ∈ HomCocycle (validExample3D K) (validExample3D K).toHomModule
      (adjointRep (validExample3D K)) 1 := by
    rw [validExample3D_cocycleOne_iff]
    exact ⟨0, 0, 1, fun x ↦ by ext j; fin_cases j <;> simp [f₀]⟩
  rw [← heq, validExample3D_coboundaryOne_iff] at hf₀_coc
  rcases hf₀_coc with ⟨_, ha₁⟩
  have h := congrFun (ha₁ ![0, 0, 1]) 2
  simp [f₀] at h

end LowDegree

end Papers.arxiv_2308_04203
