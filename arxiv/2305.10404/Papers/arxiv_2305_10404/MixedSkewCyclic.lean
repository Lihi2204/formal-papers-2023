module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.SkewCyclic

/-!
# Structural Theory of $\mathbb{F}_q\mathcal{R}$-Skew Cyclic Codes

Formalization of the mixed polynomial module $R_{\alpha,\beta}$ and Sections 2–3 structural
theorems on $\mathbb{F}_q\mathcal{R}$-skew cyclic codes of Om Prakash, Shikha Patel, and Habibul
Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*
(`arXiv:2305.10404v1`):

1. **Mixed polynomial module $R_{\alpha,\beta}$**: `MixedPolyModule` and the
   $\mathcal{R}$-linear equivalence `mixedWordToPolyModuleEquiv`.
2. **Duality preservation (Theorem 3.1)**: `IsMixedSkewCyclicCode.mixedDual_of_iterate_eq_id`,
   `IsMixedSkewCyclicCode.mixedDual_of_dvd_beta`, and `IsMixedSkewCyclicCode.mixedDual`.
3. **Submodule characterization, slices, and two-generator structure (Theorems 3.2–3.3,
   Lemmas 1–2)**: `isMixedSkewCyclicCode_iff_exists_submodule`, `mixedKernelAlpha`,
   `exists_rightDvd_generator_mixedKernelAlpha`, `exists_generator_mixedProjBeta`, and
   `exists_two_generators_mixedSkewCyclicCode`.
4. **Separability, coprime cyclic reduction, and dual-containment (Theorem 3.4, Corollary 1,
   Theorem 3.5)**: `mixedSkewCyclicCode_eq_mixedCodeProd_of_gen_zero`,
   `IsSkewCyclicCode.isCyclicCode_of_coprime`, and `mixedDual_le_mixedCodeProd_iff`.

## Main declarations

* `Papers.arxiv_2305_10404.MixedPolyModule`,
  `Papers.arxiv_2305_10404.mixedWordToPolyModuleEquiv`.
* `Papers.arxiv_2305_10404.IsMixedSkewCyclicCode.mixedDual` (Theorem 3.1),
  `Papers.arxiv_2305_10404.isMixedSkewCyclicCode_iff_exists_submodule` (Theorem 3.2),
  `Papers.arxiv_2305_10404.mixedKernelAlpha` (Lemma 1),
  `Papers.arxiv_2305_10404.exists_generator_mixedProjBeta` (Lemma 2),
  `Papers.arxiv_2305_10404.exists_two_generators_mixedSkewCyclicCode` (Theorem 3.3),
  `Papers.arxiv_2305_10404.mixedSkewCyclicCode_eq_mixedCodeProd_of_gen_zero` (Theorem 3.4),
  `Papers.arxiv_2305_10404.IsSkewCyclicCode.isCyclicCode_of_coprime` (Corollary 1), and
  `Papers.arxiv_2305_10404.mixedDual_le_mixedCodeProd_iff` (Theorem 3.5).

## Source correspondence

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 2 (lines 155–157) and Section 3 (lines 158–254: Theorems 3.1–3.5, Lemmas 1–2,
  Corollary 1).
-/

@[expose] public noncomputable section

open TauCeti TauCeti.OreExtension

namespace Papers.arxiv_2305_10404

/-! ### 1. Mixed polynomial module $R_{\alpha, \beta}$ (Section 2, lines 155–157) -/

/-- The mixed polynomial module
`R_{α, β} = SkewQuot R Θ α × SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β` with left
`SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)`-action `r * (k, t) = (etaSkewPoly Θ r • k, r • t)`
(Section 2, lines 155–157). -/
abbrev MixedPolyModule (R : Type*) [CommRing R] (Θ : R →+* R) (α β : ℕ) :=
  SkewQuot R Θ α × SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β

section MixedPolyModuleSection

variable {R : Type*} [CommRing R]

instance instModuleSkewPolyIdempRingQuot (Θ : R →+* R) (α : ℕ) :
    Module (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (SkewQuot R Θ α) :=
  Module.compHom (SkewQuot R Θ α) (etaSkewPoly Θ)

@[simp] theorem skewPolyIdempRing_smul_skewQuot (Θ : R →+* R) (α : ℕ)
    (r : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (k : SkewQuot R Θ α) :
    r • k = etaSkewPoly Θ r • k := rfl

theorem smul_mixedPolyModule (Θ : R →+* R) {α β : ℕ}
    (r : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (x : MixedPolyModule R Θ α β) :
    r • x = (etaSkewPoly Θ r • x.1, r • x.2) := rfl

theorem C_smul_mixedPolyModule (Θ : R →+* R) {α β : ℕ} (s : IdempRing R)
    (x : MixedPolyModule R Θ α β) :
    (C s : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) • x = s • x := by
  ext : 1
  · rw [smul_mixedPolyModule, etaSkewPoly_C]
    change (C (IdempRing.eta s) : SkewPoly R Θ) • x.1 = s • x.1
    refine Submodule.Quotient.induction_on _ x.1 fun p ↦ ?_
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    congr 1; apply OreExtension.ext; intro n; rw [coeff_smul, coeff_C_mul]; rfl
  · change (C s : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) • x.2 = s • x.2
    refine Submodule.Quotient.induction_on _ x.2 fun p ↦ ?_
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_C_mul]

instance instIsScalarTowerIdempRingMixedPolyModule (Θ : R →+* R) (α β : ℕ) :
    IsScalarTower (IdempRing R) (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
      (MixedPolyModule R Θ α β) where
  smul_assoc s r x := by
    ext : 1
    · change etaSkewPoly Θ (s • r) • x.1 = s • (etaSkewPoly Θ r • x.1)
      have hsr : etaSkewPoly Θ (s • r) = IdempRing.eta s • etaSkewPoly Θ r := by
        apply OreExtension.ext; intro n
        rw [coeff_etaSkewPoly, coeff_smul, coeff_smul, coeff_etaSkewPoly, smul_eq_mul, map_mul]; rfl
      rw [hsr, smul_assoc]; rfl
    · change (s • r) • x.2 = s • (r • x.2); rw [smul_assoc]

/-- Canonical `IdempRing R`-linear equivalence between `MixedWord R α β` and
`MixedPolyModule R Θ α β` for `α ≠ 0` and `β ≠ 0` (Section 2, line 155). -/
def mixedWordToPolyModuleEquiv (Θ : R →+* R) (α β : ℕ) [NeZero α] [NeZero β] :
    MixedWord R α β ≃ₗ[IdempRing R] MixedPolyModule R Θ α β where
  toFun l := (wordToSkewQuotEquiv Θ α l.1, wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β l.2)
  invFun p := ((wordToSkewQuotEquiv Θ α).symm p.1,
    (wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β).symm p.2)
  left_inv l := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' l₁ l₂ := by ext <;> simp
  map_smul' s l := by
    ext : 1
    · change wordToSkewQuotEquiv Θ α (IdempRing.eta s • l.1) = s • wordToSkewQuotEquiv Θ α l.1
      rw [map_smul]
      exact Submodule.Quotient.induction_on _ (wordToSkewQuotEquiv Θ α l.1) fun _ ↦ rfl
    · change wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β (s • l.2) =
        s • wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β l.2; rw [map_smul]

@[simp] theorem mixedWordToPolyModuleEquiv_apply (Θ : R →+* R) (α β : ℕ) [NeZero α] [NeZero β]
    (l : MixedWord R α β) :
    mixedWordToPolyModuleEquiv Θ α β l =
      (wordToSkewQuotEquiv Θ α l.1, wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β l.2) := rfl
@[simp] theorem mixedWordToPolyModuleEquiv_symm_apply (Θ : R →+* R) (α β : ℕ)
    [NeZero α] [NeZero β] (p : MixedPolyModule R Θ α β) :
    (mixedWordToPolyModuleEquiv Θ α β).symm p =
      ((wordToSkewQuotEquiv Θ α).symm p.1,
        (wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β).symm p.2) := rfl

theorem X_smul_mixedWordToPolyModuleEquiv (Θ : R →+* R) {α β : ℕ} [NeZero α] [NeZero β]
    (l : MixedWord R α β) :
    (X : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) • mixedWordToPolyModuleEquiv Θ α β l =
      mixedWordToPolyModuleEquiv Θ α β (mixedSkewShift Θ l) := by
  ext : 1
  · change etaSkewPoly Θ X • wordToSkewQuotEquiv Θ α l.1 =
      wordToSkewQuotEquiv Θ α (skewShift Θ α l.1)
    rw [etaSkewPoly_X, X_smul_wordToSkewQuotEquiv]
  · change (X : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) •
        wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β l.2 =
      wordToSkewQuotEquiv (IdempRing.liftEnd Θ) β (skewShift (IdempRing.liftEnd Θ) β l.2)
    rw [X_smul_wordToSkewQuotEquiv]

end MixedPolyModuleSection

/-! ### 2. Structural properties of $\mathbb{F}_q\mathcal{R}$-skew cyclic codes (Section 3) -/

section MixedSkewDual

private lemma skewShift_iterate_apply {S : Type*} [Semiring S] (Φ : S →+* S) (n m : ℕ)
    (v : Fin n → S) (i : Fin n) :
    ((skewShift Φ n)^[m] v) i = Φ^[m] (v (((cyclicShiftPerm n).symm)^[m] i)) := by
  induction m generalizing i with | zero => rfl | succ m ih =>
    rw [Function.iterate_succ_apply', skewShift_apply, ih, ← Function.iterate_succ_apply' Φ,
      ← Function.iterate_succ_apply (cyclicShiftPerm n).symm]

private lemma cyclicShiftPerm_symm_iterate_dvd {n L : ℕ} (hL : 0 < L) (hn : n ∣ L) (i : Fin n) :
    ((cyclicShiftPerm n).symm)^[L - 1] ((cyclicShiftPerm n).symm i) = i := by
  have hpow : (((cyclicShiftPerm n).symm)^[L] i) = i := by
    have hperm : ∀ m (j : Fin n), ((cyclicShiftPerm n).symm)^[m] j =
        ((cyclicShiftPerm n) ^ m).symm j := fun m ↦ by
      induction m with | zero => intro j; rfl | succ m ih =>
        intro j; rw [Function.iterate_succ_apply', pow_succ, Equiv.Perm.mul_def,
          Equiv.symm_trans_apply, ih]
    rw [hperm]; obtain ⟨t, rfl⟩ := hn; rw [pow_mul, cyclicShiftPerm_pow_self, one_pow]; rfl
  rwa [← Function.iterate_succ_apply (cyclicShiftPerm n).symm (L - 1) i,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hL]

private lemma ringHom_iterate_dvd {S : Type*} [Semiring S] (Φ : S →+* S) {k L : ℕ}
    (hk : k ∣ L) (hΦ : Φ^[k] = RingHom.id S) (a : S) : Φ^[L] a = a := by
  obtain ⟨t, rfl⟩ := hk; induction t with | zero => simp | succ t ih =>
    rw [mul_add, mul_one, Function.iterate_add_apply, congrFun hΦ a, RingHom.id_apply, ih]

private lemma dotProduct_skewShift_eq_zero {S : Type*} [CommSemiring S] (Φ : S →+* S)
    {n k L : ℕ} (hL : 0 < L) (hk : k ∣ L) (hn : n = 0 ∨ n ∣ L) (hΦ : Φ^[k] = RingHom.id S)
    {u v : Fin n → S} (hdot : ((skewShift Φ n)^[L - 1] u) ⬝ᵥ v = 0) :
    u ⬝ᵥ skewShift Φ n v = 0 := by
  rcases hn with rfl | hndvd
  · simp [dotProduct]
  · have hsum : (∑ i : Fin n, Φ^[L - 1] (u i) * v ((cyclicShiftPerm n).symm i)) = 0 := by
      conv_rhs => rw [← hdot, dotProduct, ← Equiv.sum_comp (cyclicShiftPerm n).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [skewShift_iterate_apply, cyclicShiftPerm_symm_iterate_dvd hL hndvd]
    have hmap := congrArg Φ hsum; rw [map_zero, map_sum] at hmap
    rw [← hmap, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← Function.iterate_succ_apply' Φ (L - 1) (u i), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hL, ringHom_iterate_dvd Φ hk hΦ (u i), skewShift_apply]

/-- **Theorem 3.1** (Section 3, `\label{thdual}`, line 163, finite-order endomorphism form):
if `C` is a `Θ`-skew cyclic mixed-alphabet code and `Θ^[k] = RingHom.id R` for some `k > 0`, then
`mixedDual C` is also `Θ`-skew cyclic. -/
theorem IsMixedSkewCyclicCode.mixedDual_of_iterate_eq_id {R : Type*} [CommRing R]
    {Θ : R →+* R} {α β : ℕ} {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C)
    {k : ℕ} (hk : 0 < k) (hΘ : Θ^[k] = RingHom.id R) :
    IsMixedSkewCyclicCode Θ (mixedDual C) := by
  have hθ : (IdempRing.liftEnd Θ)^[k] = RingHom.id (IdempRing R) :=
    (IdempRing.liftEnd_iterate_eq_id_iff Θ k).mpr hΘ
  set L := max 1 α * max 1 β * k
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.succ_le_iff.mp (le_max_left 1 α))
    (Nat.succ_le_iff.mp (le_max_left 1 β))) hk
  have hkL : k ∣ L := ⟨max 1 α * max 1 β, mul_comm _ k⟩
  have hαL : α = 0 ∨ α ∣ L := if hα : α = 0 then Or.inl hα else Or.inr ⟨max 1 β * k, by
    simp [L, max_eq_right (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hα)), mul_assoc]⟩
  have hβL : β = 0 ∨ β ∣ L := if hβ : β = 0 then Or.inl hβ else Or.inr ⟨max 1 α * k, by
    simp only [L, max_eq_right (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hβ))]; ring⟩
  have hiter : ∀ m (l : MixedWord R α β), l ∈ C → (mixedSkewShift Θ)^[m] l ∈ C := fun m l hl ↦ by
    induction m with
    | zero => exact hl
    | succ m ih => rw [Function.iterate_succ_apply']; exact hC _ ih
  have hiter_fst : ∀ m (l : MixedWord R α β), ((mixedSkewShift Θ)^[m] l).1 =
      (skewShift Θ α)^[m] l.1 := fun m l ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mixedSkewShift_fst, ih]
  have hiter_snd : ∀ m (l : MixedWord R α β), ((mixedSkewShift Θ)^[m] l).2 =
      (skewShift (IdempRing.liftEnd Θ) β)^[m] l.2 := fun m l ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mixedSkewShift_snd, ih]
  intro l' hl'; rw [mem_mixedDual_iff_dotProduct_eq_zero] at hl' ⊢; intro l hl
  have hmem := hl' ((mixedSkewShift Θ)^[L - 1] l) (hiter (L - 1) l hl)
  rw [hiter_fst, hiter_snd] at hmem
  exact ⟨dotProduct_skewShift_eq_zero Θ hL hkL hαL hΘ hmem.1,
    dotProduct_skewShift_eq_zero (IdempRing.liftEnd Θ) hL hkL hβL hθ hmem.2⟩

/-- **Theorem 3.1** (Section 3, `\label{thdual}`, line 163, paper statement): if `C` is a
`Θ`-skew cyclic code of length `(α, β)` and `∃ k > 0, k ∣ β ∧ (IdempRing.liftEnd Θ)^[k] =
RingHom.id (IdempRing R)`, then `mixedDual C` is also an `𝔽_q R`-skew cyclic code. -/
theorem IsMixedSkewCyclicCode.mixedDual_of_dvd_beta {R : Type*} [CommRing R]
    {Θ : R →+* R} {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) {C : MixedLinearCode R α β}
    (hC : IsMixedSkewCyclicCode Θ C)
    (hdiv : ∃ k > 0, k ∣ β ∧ (IdempRing.liftEnd Θ)^[k] = RingHom.id (IdempRing R)) :
    IsMixedSkewCyclicCode Θ (mixedDual C) := by
  obtain ⟨k, hk, hkβ, hθ⟩ := hdiv
  have hΘ : Θ^[k] = RingHom.id R := (IdempRing.liftEnd_iterate_eq_id_iff Θ k).mp hθ
  set L := Nat.lcm α β
  have hL : 0 < L := Nat.lcm_pos hα hβ
  have hαL : α = 0 ∨ α ∣ L := Or.inr (Nat.dvd_lcm_left α β)
  have hβL : β = 0 ∨ β ∣ L := Or.inr (Nat.dvd_lcm_right α β)
  have hkL : k ∣ L := hkβ.trans (Nat.dvd_lcm_right α β)
  have hiter : ∀ m (l : MixedWord R α β), l ∈ C → (mixedSkewShift Θ)^[m] l ∈ C := fun m l hl ↦ by
    induction m with
    | zero => exact hl
    | succ m ih => rw [Function.iterate_succ_apply']; exact hC _ ih
  have hiter_fst : ∀ m (l : MixedWord R α β), ((mixedSkewShift Θ)^[m] l).1 =
      (skewShift Θ α)^[m] l.1 := fun m l ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mixedSkewShift_fst, ih]
  have hiter_snd : ∀ m (l : MixedWord R α β), ((mixedSkewShift Θ)^[m] l).2 =
      (skewShift (IdempRing.liftEnd Θ) β)^[m] l.2 := fun m l ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mixedSkewShift_snd, ih]
  intro l' hl'; rw [mem_mixedDual_iff_dotProduct_eq_zero] at hl' ⊢; intro l hl
  have hmem := hl' ((mixedSkewShift Θ)^[L - 1] l) (hiter (L - 1) l hl)
  rw [hiter_fst, hiter_snd] at hmem
  exact ⟨dotProduct_skewShift_eq_zero Θ hL hkL hαL hΘ hmem.1,
    dotProduct_skewShift_eq_zero (IdempRing.liftEnd Θ) hL hkL hβL hθ hmem.2⟩

/-- **Theorem 3.1** (Section 3, `\label{thdual}`, line 163, finite-ring automorphism form):
over a finite commutative ring `R` with an automorphism `Θ : R ≃+* R`, the dual `mixedDual C`
of any `𝔽_q R`-skew cyclic code `C` is again an `𝔽_q R`-skew cyclic code. -/
theorem IsMixedSkewCyclicCode.mixedDual {R : Type*} [CommRing R] [Finite R]
    {Θ : R ≃+* R} {α β : ℕ} {C : MixedLinearCode R α β}
    (hC : IsMixedSkewCyclicCode Θ.toRingHom C) :
    IsMixedSkewCyclicCode Θ.toRingHom (mixedDual C) := by
  let e : Equiv.Perm R := Θ.toEquiv
  have hpow : (Θ.toRingHom : R →+* R)^[orderOf e] = RingHom.id R := by
    ext a; have hperm : ∀ m (x : R), (Θ.toRingHom : R →+* R)^[m] x = (e ^ m) x := fun m ↦ by
      induction m with | zero => intro x; rfl | succ m ih =>
        intro x; rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]; rfl
    rw [hperm, pow_orderOf_eq_one e]; rfl
  exact hC.mixedDual_of_iterate_eq_id (orderOf_pos e) hpow

end MixedSkewDual

section MixedSubmoduleAndGenerators

variable {R : Type*} [CommRing R]

/-- **Theorem 3.2** (Section 3, line 181): an `IdempRing R`-linear code `C : MixedLinearCode R α β`
(`α ≠ 0`, `β ≠ 0`) is an `𝔽_q R`-skew cyclic code if and only if its image in
`MixedPolyModule R Θ α β` is closed under the left `SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)`
action. -/
theorem isMixedSkewCyclicCode_iff_exists_submodule (Θ : R →+* R) {α β : ℕ}
    [NeZero α] [NeZero β] (C : MixedLinearCode R α β) :
    IsMixedSkewCyclicCode Θ C ↔
      ∃ S : Submodule (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (MixedPolyModule R Θ α β),
        (S : Set (MixedPolyModule R Θ α β)) =
          (C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap : Set _) := by
  constructor
  · intro hC
    have hsmul : ∀ (r : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (x : MixedPolyModule R Θ α β),
        x ∈ C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap →
          r • x ∈ C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap := fun r x hx ↦ by
      induction r using TauCeti.OreExtension.induction_on_mul generalizing x with
      | C s => obtain ⟨l, hl, rfl⟩ := hx; refine ⟨s • l, C.smul_mem s hl, ?_⟩
               rw [LinearEquiv.coe_coe, map_smul, C_smul_mixedPolyModule]
      | X => rcases hx with ⟨l, hl, rfl⟩
             exact ⟨mixedSkewShift Θ l, hC l hl, (X_smul_mixedWordToPolyModuleEquiv Θ l).symm⟩
      | add _ _ ih₁ ih₂ => rw [add_smul]; exact Submodule.add_mem _ (ih₁ x hx) (ih₂ x hx)
      | mul _ _ ih₁ ih₂ => rw [mul_smul]; exact ih₁ _ (ih₂ x hx)
    exact ⟨⟨(C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap).toAddSubmonoid, hsmul⟩, rfl⟩
  · rintro ⟨S, hS⟩ l hl
    have hXmem : (X : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) •
        mixedWordToPolyModuleEquiv Θ α β l ∈ S :=
      S.smul_mem X (by rw [← SetLike.mem_coe, hS]; exact ⟨l, hl, rfl⟩)
    rw [X_smul_mixedWordToPolyModuleEquiv, ← SetLike.mem_coe, hS] at hXmem
    obtain ⟨l', hl', heq⟩ := hXmem; exact (mixedWordToPolyModuleEquiv Θ α β).injective heq ▸ hl'

/-- The image of a skew cyclic mixed code `C` as a left
`SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)`-submodule of `MixedPolyModule R Θ α β`. -/
def toMixedPolySubmodule {Θ : R →+* R} {α β : ℕ} [NeZero α] [NeZero β]
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    Submodule (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)) (MixedPolyModule R Θ α β) :=
  Classical.choose ((isMixedSkewCyclicCode_iff_exists_submodule Θ C).mp hC)

@[simp] theorem mem_toMixedPolySubmodule_iff {Θ : R →+* R} {α β : ℕ} [NeZero α] [NeZero β]
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) (p : MixedPolyModule R Θ α β) :
    p ∈ toMixedPolySubmodule hC ↔ (mixedWordToPolyModuleEquiv Θ α β).symm p ∈ C := by
  have hspec := Classical.choose_spec ((isMixedSkewCyclicCode_iff_exists_submodule Θ C).mp hC)
  rw [← SetLike.mem_coe, toMixedPolySubmodule, hspec]
  simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨l, hl, h⟩ ↦ by simpa [← h] using hl,
    fun hl ↦ ⟨_, hl, (mixedWordToPolyModuleEquiv Θ α β).apply_symm_apply p⟩⟩

/-- The kernel slice `N = {x : Fin α → R | (x, 0) ∈ C}` of a mixed linear code `C` (Section 3,
line 194). -/
def mixedKernelAlpha {α β : ℕ} (C : MixedLinearCode R α β) : LinearCode R (Fin α) where
  carrier := {x : Fin α → R | (x, (0 : Fin β → IdempRing R)) ∈ C}
  zero_mem' := C.zero_mem
  add_mem' {x₁ x₂} hx₁ hx₂ := by
    change (x₁ + x₂, (0 : Fin β → IdempRing R)) ∈ C; convert C.add_mem hx₁ hx₂ using 1; simp
  smul_mem' c {x} hx := by
    change (c • x, (0 : Fin β → IdempRing R)) ∈ C
    convert C.smul_mem (algebraMap R (IdempRing R) c) hx using 1; ext <;> simp

@[simp, grind =] theorem mem_mixedKernelAlpha_iff {α β : ℕ} {C : MixedLinearCode R α β}
    {x : Fin α → R} : x ∈ mixedKernelAlpha C ↔ (x, (0 : Fin β → IdempRing R)) ∈ C := Iff.rfl

theorem isSkewCyclicCode_mixedKernelAlpha (Θ : R →+* R) {α β : ℕ}
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    IsSkewCyclicCode Θ (mixedKernelAlpha C) := fun x hx ↦ by
  rw [mem_mixedKernelAlpha_iff] at hx ⊢
  have h0 : mixedSkewShift Θ (x, (0 : Fin β → IdempRing R)) = (skewShift Θ α x, 0) := by
    ext <;> simp
  exact h0 ▸ hC (x, 0) hx

theorem isSkewCyclicCode_mixedProjBeta (Θ : R →+* R) {α β : ℕ}
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    IsSkewCyclicCode (IdempRing.liftEnd Θ) (mixedProjBeta C) := fun y ⟨x, hxy⟩ ↦
  ⟨skewShift Θ α x, hC (x, y) hxy⟩

end MixedSubmoduleAndGenerators

section FieldMixedStructure

variable {F : Type*} [Field F]

/-- **Lemma 1** (Section 3, `\label{lem1}`, line 195): over a field `F` with automorphism
`Θ : F ≃+* F` (`α ≠ 0`), `mixedKernelAlpha C` is a `Θ`-skew cyclic code generated by a right
divisor `f` of `X ^ α - 1`. -/
theorem exists_rightDvd_generator_mixedKernelAlpha (Θ : F ≃+* F) {α β : ℕ} [NeZero α]
    {C : MixedLinearCode F α β} (hC : IsMixedSkewCyclicCode Θ.toRingHom C) :
    ∃ f : SkewPoly F Θ.toRingHom,
      (∃ h : SkewPoly F Θ.toRingHom, h * f = X ^ α - 1) ∧
        mixedKernelAlpha C = skewCyclicCodeOfGenPoly Θ.toRingHom α f :=
  exists_rightDvd_generator_skewCyclicCode Θ (isSkewCyclicCode_mixedKernelAlpha Θ.toRingHom hC)

/-- **Lemma 2** (Section 3, `\label{lem2}`, line 202): over a field `F` with automorphism
`Θ : F ≃+* F` (`β ≠ 0`), `mixedProjBeta C` is an `(IdempRing.liftEnd Θ)`-skew cyclic code
generated by `xi1 • ofBaseSkewPoly Θ g₁ + xi2 • ofBaseSkewPoly Θ g₂` where `g₁, g₂` right-divide
`X ^ β - 1`. -/
theorem exists_generator_mixedProjBeta (Θ : F ≃+* F) {α β : ℕ} [NeZero β]
    {C : MixedLinearCode F α β} (hC : IsMixedSkewCyclicCode Θ.toRingHom C) :
    ∃ g₁ g₂ : SkewPoly F Θ.toRingHom,
      (∃ h₁ : SkewPoly F Θ.toRingHom, h₁ * g₁ = X ^ β - 1) ∧
      (∃ h₂ : SkewPoly F Θ.toRingHom, h₂ * g₂ = X ^ β - 1) ∧
      mixedProjBeta C = skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ.toRingHom) β
        ((IdempRing.xi1 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₁ +
          (IdempRing.xi2 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₂) :=
  exists_generator_skewCyclicCode_idempRing Θ (isSkewCyclicCode_mixedProjBeta Θ.toRingHom hC)

/-- **Theorem 3.3** (Section 3, line 211): any `𝔽_q R`-skew cyclic code `C` of length `(α, β)`
(`α ≠ 0`, `β ≠ 0`) over a field `F` with automorphism `Θ : F ≃+* F` corresponds to the left
`SkewPoly (IdempRing F) (IdempRing.liftEnd Θ)`-submodule of `MixedPolyModule F Θ α β` generated
by `(mk f, 0)` and `(mBar, mk g)`, where `f` right-divides `X ^ α - 1` and
`g = xi1 • ofBaseSkewPoly Θ g₁ + xi2 • ofBaseSkewPoly Θ g₂` with `g₁, g₂` right-dividing
`X ^ β - 1`. -/
theorem exists_two_generators_mixedSkewCyclicCode (Θ : F ≃+* F) {α β : ℕ}
    [NeZero α] [NeZero β] {C : MixedLinearCode F α β}
    (hC : IsMixedSkewCyclicCode Θ.toRingHom C) :
    ∃ (f g₁ g₂ : SkewPoly F Θ.toRingHom) (mBar : SkewQuot F Θ.toRingHom α),
      (∃ h : SkewPoly F Θ.toRingHom, h * f = X ^ α - 1) ∧
      (∃ h₁ : SkewPoly F Θ.toRingHom, h₁ * g₁ = X ^ β - 1) ∧
      (∃ h₂ : SkewPoly F Θ.toRingHom, h₂ * g₂ = X ^ β - 1) ∧
      toMixedPolySubmodule hC =
        Submodule.span (SkewPoly (IdempRing F) (IdempRing.liftEnd Θ.toRingHom))
          {((Submodule.Quotient.mk f : SkewQuot F Θ.toRingHom α),
              (0 : SkewQuot (IdempRing F) (IdempRing.liftEnd Θ.toRingHom) β)),
            (mBar, Submodule.Quotient.mk
              ((IdempRing.xi1 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₁ +
                (IdempRing.xi2 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₂))} := by
  obtain ⟨f, hf_dvd, hf_eq⟩ := exists_rightDvd_generator_mixedKernelAlpha Θ hC
  obtain ⟨g₁, g₂, hg₁_dvd, hg₂_dvd, hg_eq⟩ := exists_generator_mixedProjBeta Θ hC
  set g : SkewPoly (IdempRing F) (IdempRing.liftEnd Θ.toRingHom) :=
    (IdempRing.xi1 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₁ +
      (IdempRing.xi2 : IdempRing F) • ofBaseSkewPoly Θ.toRingHom g₂
  obtain ⟨x₀, hx₀⟩ : (wordToSkewQuotEquiv (IdempRing.liftEnd Θ.toRingHom) β).symm
      (Submodule.Quotient.mk g) ∈ mixedProjBeta C := by
    rw [hg_eq, mem_skewCyclicCodeOfGenPoly_iff, ← wordToSkewQuotEquiv_apply,
      (wordToSkewQuotEquiv _ _).apply_symm_apply]; exact Submodule.subset_span rfl
  set mBar : SkewQuot F Θ.toRingHom α := wordToSkewQuotEquiv Θ.toRingHom α x₀
  have hmg_mem : (mBar, (Submodule.Quotient.mk g :
      SkewQuot (IdempRing F) (IdempRing.liftEnd Θ.toRingHom) β)) ∈ toMixedPolySubmodule hC := by
    rw [mem_toMixedPolySubmodule_iff, mixedWordToPolyModuleEquiv_symm_apply]
    dsimp only [mBar]; rw [LinearEquiv.symm_apply_apply]; exact hx₀
  refine ⟨f, g₁, g₂, mBar, hf_dvd, hg₁_dvd, hg₂_dvd, le_antisymm ?_ ?_⟩
  · rintro ⟨k, t⟩ hkt; rw [mem_toMixedPolySubmodule_iff] at hkt
    have ht_mem : (wordToSkewQuotEquiv (IdempRing.liftEnd Θ.toRingHom) β).symm t ∈
        skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ.toRingHom) β g :=
      hg_eq ▸ ⟨(wordToSkewQuotEquiv Θ.toRingHom α).symm k, hkt⟩
    rw [mem_skewCyclicCodeOfGenPoly_iff, ← wordToSkewQuotEquiv_apply,
      (wordToSkewQuotEquiv _ _).apply_symm_apply, Submodule.mem_span_singleton] at ht_mem
    obtain ⟨h, hht⟩ := ht_mem
    have hdiff_fst : (k - etaSkewPoly Θ.toRingHom h • mBar,
        (0 : SkewQuot (IdempRing F) (IdempRing.liftEnd Θ.toRingHom) β)) ∈
        toMixedPolySubmodule hC := by
      convert (toMixedPolySubmodule hC).sub_mem ((mem_toMixedPolySubmodule_iff hC _).mpr hkt)
        ((toMixedPolySubmodule hC).smul_mem h hmg_mem) using 1
      ext : 1; · rfl
      · change 0 = t - h • Submodule.Quotient.mk g; rw [hht, sub_self]
    rw [mem_toMixedPolySubmodule_iff, mixedWordToPolyModuleEquiv_symm_apply, map_zero] at hdiff_fst
    have hk_mem : (wordToSkewQuotEquiv Θ.toRingHom α).symm
        (k - etaSkewPoly Θ.toRingHom h • mBar) ∈ skewCyclicCodeOfGenPoly Θ.toRingHom α f :=
      hf_eq ▸ hdiff_fst
    rw [mem_skewCyclicCodeOfGenPoly_iff, ← wordToSkewQuotEquiv_apply,
      (wordToSkewQuotEquiv _ _).apply_symm_apply, Submodule.mem_span_singleton] at hk_mem
    obtain ⟨d, hd⟩ := hk_mem
    have hdecomp : (k, t) = ofBaseSkewPoly Θ.toRingHom d •
        ((Submodule.Quotient.mk f : SkewQuot F Θ.toRingHom α), 0) +
        h • (mBar, Submodule.Quotient.mk g) := by
      ext : 1
      · change k = etaSkewPoly Θ.toRingHom (ofBaseSkewPoly Θ.toRingHom d) •
            (Submodule.Quotient.mk f : SkewQuot F Θ.toRingHom α) +
          etaSkewPoly Θ.toRingHom h • mBar
        rw [etaSkewPoly_ofBaseSkewPoly, hd, sub_add_cancel]
      · change t = ofBaseSkewPoly Θ.toRingHom d • (0 : SkewQuot (IdempRing F)
            (IdempRing.liftEnd Θ.toRingHom) β) + h • Submodule.Quotient.mk g
        rw [smul_zero, zero_add, hht]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]; rintro p (rfl | rfl)
    · rw [SetLike.mem_coe, mem_toMixedPolySubmodule_iff, mixedWordToPolyModuleEquiv_symm_apply,
        map_zero]
      change (wordToSkewQuotEquiv Θ.toRingHom α).symm (Submodule.Quotient.mk f) ∈
        mixedKernelAlpha C
      rw [hf_eq, mem_skewCyclicCodeOfGenPoly_iff, ← wordToSkewQuotEquiv_apply,
        (wordToSkewQuotEquiv _ _).apply_symm_apply]; exact Submodule.subset_span rfl
    · exact hmg_mem

end FieldMixedStructure

section SeparabilityAndCoprime

variable {R : Type*} [CommRing R]

/-- **Theorem 3.4** (Section 3, line 226): if a mixed code `C : MixedLinearCode R α β` (`α ≠ 0`,
`β ≠ 0`) corresponds to the left `SkewPoly (IdempRing R) (IdempRing.liftEnd Θ)`-submodule of
`MixedPolyModule R Θ α β` generated by `(mk f, 0)` and `(0, mk g)`, then
`C = mixedCodeProd (skewCyclicCodeOfGenPoly Θ α f) (skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ)
β g)`. -/
theorem mixedSkewCyclicCode_eq_mixedCodeProd_of_gen_zero (Θ : R →+* R) {α β : ℕ}
    [NeZero α] [NeZero β] (C : MixedLinearCode R α β)
    (f : SkewPoly R Θ) (g : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
    (hgen : (C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap : Set _) =
      ((Submodule.span (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
        {((Submodule.Quotient.mk f : SkewQuot R Θ α),
            (0 : SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β)),
          (0, Submodule.Quotient.mk g)} :
          Submodule (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
            (MixedPolyModule R Θ α β)) : Set (MixedPolyModule R Θ α β))) :
    C = mixedCodeProd (skewCyclicCodeOfGenPoly Θ α f)
      (skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ) β g) := by
  ext ⟨x, y⟩
  have hmem : (x, y) ∈ C ↔ mixedWordToPolyModuleEquiv Θ α β (x, y) ∈
      Submodule.span (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
        {((Submodule.Quotient.mk f : SkewQuot R Θ α),
            (0 : SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β)),
          (0, Submodule.Quotient.mk g)} := by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe (p := Submodule.span _ _), ← hgen]
    simp only [SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun h ↦ ⟨(x, y), h, rfl⟩,
      fun ⟨l, hl, heq⟩ ↦ (mixedWordToPolyModuleEquiv Θ α β).injective heq ▸ hl⟩
  rw [hmem, mem_mixedCodeProd_iff, mem_skewCyclicCodeOfGenPoly_iff,
    mem_skewCyclicCodeOfGenPoly_iff, Submodule.mem_span_pair,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r₁, r₂, hr⟩
    have hr1 := congrArg Prod.fst hr; have hr2 := congrArg Prod.snd hr
    simp only [smul_mixedPolyModule, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      zero_add, mixedWordToPolyModuleEquiv_apply, wordToSkewQuotEquiv_apply] at hr1 hr2
    exact ⟨⟨etaSkewPoly Θ r₁, hr1⟩, ⟨r₂, hr2⟩⟩
  · rintro ⟨⟨d, hd⟩, ⟨r₂, hr₂⟩⟩; refine ⟨ofBaseSkewPoly Θ d, r₂, ?_⟩
    ext : 1
    · change etaSkewPoly Θ (ofBaseSkewPoly Θ d) • (Submodule.Quotient.mk f : SkewQuot R Θ α) +
          etaSkewPoly Θ r₂ • 0 = Submodule.Quotient.mk (wordToSkewPoly Θ x)
      rw [etaSkewPoly_ofBaseSkewPoly, smul_zero, add_zero, hd]
    · change ofBaseSkewPoly Θ d • (0 : SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β) +
          r₂ • Submodule.Quotient.mk g =
        Submodule.Quotient.mk (wordToSkewPoly (IdempRing.liftEnd Θ) y)
      rw [smul_zero, zero_add, hr₂]

/-- **Corollary 1** (Section 3, `\label{cor1}`, line 233, single-code part): if
`Θ^[k] = RingHom.id S` and `Nat.Coprime α k`, then every `Θ`-skew cyclic code of length `α` over
`S` is an ordinary cyclic code (`TauCeti.IsCyclicCode`). -/
theorem IsSkewCyclicCode.isCyclicCode_of_coprime {S : Type*} [Semiring S] {Θ : S →+* S}
    {k α : ℕ} {C' : LinearCode S (Fin α)} (hΘ : Θ^[k] = RingHom.id S)
    (hcop : Nat.Coprime α k) (hC' : IsSkewCyclicCode Θ C') : TauCeti.IsCyclicCode C' := by
  have hiter : ∀ m (v : Fin α → S), v ∈ C' → (skewShift Θ α)^[m] v ∈ C' := fun m v hv ↦ by
    induction m with
    | zero => exact hv
    | succ m ih => rw [Function.iterate_succ_apply']; exact hC' _ ih
  intro v hv; rcases Nat.lt_trichotomy α 1 with hα0 | rfl | hα1
  · have hα : α = 0 := Nat.lt_one_iff.mp hα0
    subst hα; simpa [Subsingleton.elim (cyclicShift S 0 v) v] using hv
  · have hcyc : cyclicShift S 1 v = v := by
      ext i; rw [cyclicShift_apply]; congr 1; exact Subsingleton.elim _ _
    simpa [hcyc] using hv
  · obtain ⟨m, hm1, hm2⟩ := Nat.chineseRemainder hcop 1 0
    have hk_dvd : k ∣ m := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hm2)
    have hα_mod : m % α = 1 := by
      have hm1' : m % α = 1 % α := hm1; simpa [Nat.mod_eq_of_lt hα1] using hm1'
    have hperm_eq : ∀ i : Fin α, ((cyclicShiftPerm α).symm)^[m] i = (cyclicShiftPerm α).symm i :=
      fun i ↦ by
        have hperm : ∀ t (j : Fin α), ((cyclicShiftPerm α).symm)^[t] j =
            ((cyclicShiftPerm α) ^ t).symm j := fun t ↦ by
          induction t with | zero => intro j; rfl | succ t ih =>
            intro j; rw [Function.iterate_succ_apply', pow_succ, Equiv.Perm.mul_def,
              Equiv.symm_trans_apply, ih]
        rw [hperm, ← Nat.div_add_mod m α, hα_mod, pow_add, pow_mul, cyclicShiftPerm_pow_self,
          one_pow, one_mul, pow_one]
    have hshift_eq : (skewShift Θ α)^[m] v = cyclicShift S α v := by
      ext i; rw [skewShift_iterate_apply, hperm_eq i, ringHom_iterate_dvd Θ hk_dvd hΘ,
        cyclicShift_apply]
    rw [← hshift_eq]; exact hiter m v hv

/-- **Corollary 1** (Section 3, `\label{cor1}`, line 233): when `Nat.Coprime α k` with
`Θ^[k] = RingHom.id R` and `C` is generated by `(mk f, 0)` and `(0, mk g)`, `C` decomposes as
`mixedCodeProd C' mathscrC` where `C'` is a cyclic code of length `α` over `R` and `mathscrC` is a
skew cyclic code of length `β` over `IdempRing R`. -/
theorem mixedSkewCyclicCode_eq_mixedCodeProd_isCyclic_of_coprime (Θ : R →+* R) {k α β : ℕ}
    [NeZero α] [NeZero β] (hΘ : Θ^[k] = RingHom.id R) (hcop : Nat.Coprime α k)
    (C : MixedLinearCode R α β) (f : SkewPoly R Θ)
    (g : SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
    (hgen : (C.map (mixedWordToPolyModuleEquiv Θ α β).toLinearMap : Set _) =
      ((Submodule.span (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
        {((Submodule.Quotient.mk f : SkewQuot R Θ α),
            (0 : SkewQuot (IdempRing R) (IdempRing.liftEnd Θ) β)),
          (0, Submodule.Quotient.mk g)} :
          Submodule (SkewPoly (IdempRing R) (IdempRing.liftEnd Θ))
            (MixedPolyModule R Θ α β)) : Set (MixedPolyModule R Θ α β))) :
    C = mixedCodeProd (skewCyclicCodeOfGenPoly Θ α f)
        (skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ) β g) ∧
      TauCeti.IsCyclicCode (skewCyclicCodeOfGenPoly Θ α f) ∧
      IsSkewCyclicCode (IdempRing.liftEnd Θ)
        (skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ) β g) :=
  ⟨mixedSkewCyclicCode_eq_mixedCodeProd_of_gen_zero Θ C f g hgen,
    (isSkewCyclicCode_skewCyclicCodeOfGenPoly Θ f).isCyclicCode_of_coprime hΘ hcop,
    isSkewCyclicCode_skewCyclicCodeOfGenPoly (IdempRing.liftEnd Θ) g⟩

/-- **Theorem 3.5** (Section 3, `\label{sep}`, line 246): a separable mixed-alphabet code
`mixedCodeProd C' mathscrC` is dual-containing if and only if both `C'` and `mathscrC` are
dual-containing. -/
theorem mixedDual_le_mixedCodeProd_iff {α β : ℕ} (C' : LinearCode R (Fin α))
    (mathscrC : LinearCode (IdempRing R) (Fin β)) :
    C'.euclideanDual ≤ C' ∧ mathscrC.euclideanDual ≤ mathscrC ↔
      mixedDual (mixedCodeProd C' mathscrC) ≤ mixedCodeProd C' mathscrC := by
  rw [mixedDual_mixedCodeProd, mixedCodeProd_le_mixedCodeProd_iff]

/-- Equality-hypothesis formulation of **Theorem 3.5** (Section 3, `\label{sep}`, line 246). -/
theorem mixedDual_le_iff_of_eq_mixedCodeProd {α β : ℕ} {C : MixedLinearCode R α β}
    {C' : LinearCode R (Fin α)} {mathscrC : LinearCode (IdempRing R) (Fin β)}
    (hC : C = mixedCodeProd C' mathscrC) :
    C'.euclideanDual ≤ C' ∧ mathscrC.euclideanDual ≤ mathscrC ↔ mixedDual C ≤ C := by
  rw [hC, mixedDual_le_mixedCodeProd_iff]

end SeparabilityAndCoprime

end Papers.arxiv_2305_10404
