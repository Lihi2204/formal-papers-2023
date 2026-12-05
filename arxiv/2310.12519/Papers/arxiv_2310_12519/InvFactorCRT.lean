/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2310_12519.Multiplicativity

/-!
# Chinese Remainder Theorem Decomposition of Invariant-Factor Classes

Formalizes Corollary 2.2 of `arXiv:2310.12519v1` (lines 207–212):
1. **Matrix invariant-factor CRT compatibility**: proves that `Matrix.hnfSetEquivProd` and
   `Matrix.hnfSetEquivPiOfPairwiseCoprime` preserve invariant factors multiplicatively and induce
   bijections on `Matrix.HNFInvFactorSet`.
2. **Prime-component decomposition of `ZLattice.InvFactorClass` (Corollary 2.2)**: constructs the
   equivalence `ZLattice.invFactorClassEquivPiDistinctPrimes` between `InvFactorClass Λ d` and
   `∀ k, PrimePowerClass Λ (p k) (α k)`, and deduces the product formula
   `f(d_1, ..., d_n) = ∏ k, f_{α_k}(p_k)` (`ZLattice.invFactorClassCount_eq_prod_distinctPrimes`).

## Main declarations

* `Matrix.HNFSet.invariantFactor_hnfSetEquivProd`, `Matrix.hnfInvFactorSetEquivProd`,
  `Matrix.hnfInvFactorSetEquivPiOfPairwiseCoprime`.
* `ZLattice.invFactorClassEquivPiDistinctPrimes`,
  `ZLattice.invFactorClassCount_eq_prod_distinctPrimes`,
  `ZLattice.intInvFactorClassCount_eq_prod_distinctPrimes`.

## Source correspondence

Corresponds to `main.tex`, Section 2.3, Corollary `\label{cor:2.2}`
(lines 207–212).
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped Function _root_.Matrix Pointwise

/-! ## Corollary 2.2: CRT Decomposition of Invariant-Factor Classes -/
namespace Matrix
open _root_.Matrix
section InvariantFactorCRT
private lemma hnfSet_invariantFactor_dvd_det {n m : ℕ} (H : HNFSet n m) (i : Fin n) :
    (Matrix.invariantFactor H.1) i ∣ m := by
  have hprod : ∏ j : Fin n, (Matrix.invariantFactor H.1) j = m := by
    rw [prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF), H.det_eq,
      Int.natAbs_natCast]
  simpa [hprod] using Finset.dvd_prod_of_mem (fun j : Fin
    n ↦ (Matrix.invariantFactor H.1) j) (mem_univ i)
/-- **Invariant-factor CRT compatibility for `Matrix.hnfSetEquivProd`**: under
`hnfSetEquivProd n hcop H = (H₁, H₂)`,
`H.1.invariantFactor i = H₁.1.invariantFactor i * H₂.1.invariantFactor i`. -/
theorem HNFSet.invariantFactor_hnfSetEquivProd {n a b : ℕ} (hcop : a.Coprime b)
    (H : HNFSet n (a * b)) (i : Fin n) : (Matrix.invariantFactor H.1) i =
      (Matrix.invariantFactor ((hnfSetEquivProd n hcop H).1.1)) i *
        (Matrix.invariantFactor ((hnfSetEquivProd n hcop H).2.1)) i := by
  set p := hnfSetEquivProd n hcop H; set H₁ := p.1; set H₂ := p.2
  let f : Fin n → ℕ := fun j ↦ (Matrix.invariantFactor H₁.1) j * (Matrix.invariantFactor H₂.1) j
  have inv_dvd : ∀ {m : ℕ} (K : HNFSet n m) ⦃u v : Fin n⦄, u ≤ v →
      (Matrix.invariantFactor K.1) u ∣ (Matrix.invariantFactor K.1) v := fun K u v huv ↦ by
    suffices h : ∀ (t : ℕ) (ht : u.1 + t < n),
        (Matrix.invariantFactor K.1) u.1 ∣ (Matrix.invariantFactor K.1) (u.1 + t) by
      simpa [Nat.add_sub_cancel' (Fin.val_le_of_le huv)] using h (v.1 - u.1) (by omega)
    intro t; induction t with
    | zero => intro _; exact dvd_rfl
    | succ t ih =>
      intro ht; exact dvd_trans (ih (by
        omega)) (invariantFactor_dvd_succ (Matrix.IsRowHNF.det_ne_zero K.isRowHNF) ht)
  have hcop_j : ∀ j : Fin
    n, ((Matrix.invariantFactor H₁.1) j).Coprime ((Matrix.invariantFactor H₂.1) j) :=
    fun j ↦ (hcop.coprime_dvd_left (hnfSet_invariantFactor_dvd_det H₁ j)).coprime_dvd_right
      (hnfSet_invariantFactor_dvd_det H₂ j)
  have e_f : ((Fin n → ℤ) ⧸ (Matrix.rowLattice H.1)) ≃+ (∀ j : Fin n, ZMod (f j)) :=
    (Submodule.quotEquivOfEq _ _ (rowLattice_hnfSetEquivProd_inf hcop H).symm).toAddEquiv.trans <|
      (_root_.Papers.arxiv_2310_12519.Submodule.quotientInfAddEquivProd
        (rowLattice_hnfSetEquivProd_sup hcop H)).trans <|
      ((rowLatticeQuotientAddEquiv H₁.1 (Matrix.IsRowHNF.det_ne_zero H₁.isRowHNF)).prodCongr
        (rowLatticeQuotientAddEquiv H₂.1 (Matrix.IsRowHNF.det_ne_zero H₂.isRowHNF))).trans <|
      { toFun := fun q j ↦ (q.1 j, q.2 j), invFun := fun g ↦ (fun j ↦ (g j).1, fun j ↦ (g j).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl :
          _ ≃+ (∀ j : Fin
            n, ZMod ((Matrix.invariantFactor H₁.1) j) × ZMod
              ((Matrix.invariantFactor H₂.1) j))}.trans
        (AddEquiv.piCongrRight fun j ↦ (ZMod.chineseRemainder (hcop_j j)).toAddEquiv.symm)
  let Λ₀ : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have hdim : n = Module.finrank ℝ (Fin n → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let b₀ : Module.Basis (Fin n) ℤ Λ₀ := (ZLattice.canonicalBasis Λ₀).reindex (finCongr hdim.symm)
  let D : Matrix (Fin n) (Fin n) ℤ := diagonal fun j ↦ (f j : ℤ)
  have hD_snf : (Matrix.IsSNF D) := (isSNF_diagonal_iff fun j ↦ (f j : ℤ)).mpr
    ⟨fun j ↦ Nat.cast_pos.mpr (mul_pos (invariantFactor_pos
      (Matrix.IsRowHNF.det_ne_zero H₁.isRowHNF) j.isLt)
        (invariantFactor_pos (Matrix.IsRowHNF.det_ne_zero H₂.isRowHNF) j.isLt)),
      fun _ _ hij ↦ Int.ofNat_dvd.mpr (mul_dvd_mul (inv_dvd H₁ hij) (inv_dvd H₂ hij))⟩
  have hD_det : D.det = ((a * b : ℕ) : ℤ) := by
    have hprod_eq : ∀ {m : ℕ} (K : HNFSet n m), ∏ j : Fin
      n, ((Matrix.invariantFactor K.1) j : ℤ) = m :=
      fun K ↦ by have := prod_invariantFactor_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero K.isRowHNF)
                 rw [K.det_eq, Int.natAbs_natCast] at this; exact_mod_cast this
    rw [det_diagonal, show (∏ j : Fin n, (f j : ℤ)) =
      (∏ j : Fin n, ((Matrix.invariantFactor H₁.1) j : ℤ)) * ∏ j : Fin
        n, ((Matrix.invariantFactor H₂.1) j : ℤ)
      from by simp [f, Finset.prod_mul_distrib], hprod_eq H₁, hprod_eq H₂, Nat.cast_mul]
  have hrow : ∀ K : HNFSet n (a * b), (Matrix.rowLattice K.1) =
      (((ZLattice.sublatticeEquivHNF b₀ (a * b)).symm K).1.toSubmodule.comap Λ₀.subtype).map
        (b₀.equivFun : Λ₀ →ₗ[ℤ] (Fin n → ℤ)) := fun K ↦ by
    have h := ZLattice.rowLattice_sublatticeEquivHNF b₀ (a * b)
      ((ZLattice.sublatticeEquivHNF b₀ (a * b)).symm K)
    rwa [(ZLattice.sublatticeEquivHNF b₀ (a * b)).apply_symm_apply K] at h
  have hinv_eq := ZLattice.Sublattice.unimodularEquiv_iff_invariantFactor_eq.mp <|
    ZLattice.Sublattice.unimodularEquiv_iff_nonempty_quotientAddEquiv.mpr
      ⟨((Submodule.Quotient.equiv _ _ b₀.equivFun (hrow H).symm).toAddEquiv.trans e_f).trans
        ((Submodule.Quotient.equiv _ _ b₀.equivFun
          (hrow ⟨D, hD_snf.isRowHNF, hD_det⟩).symm).toAddEquiv.trans
          (diagonalRowLatticeQuotientAddEquiv f)).symm⟩
  rw [ZLattice.Sublattice.invariantFactor_eq_of_rowLattice_eq b₀ hdim (hrow H) i,
    congrFun hinv_eq (Fin.cast hdim i),
    ← ZLattice.Sublattice.invariantFactor_eq_of_rowLattice_eq b₀ hdim
      (hrow ⟨D, hD_snf.isRowHNF, hD_det⟩) i]
  simpa [D] using hD_snf.invariantFactor_eq i
theorem HNFSet.invariantFactor_hnfSetEquivProd_fst {n a b : ℕ} (hcop : a.Coprime b)
    (H : HNFSet n (a * b)) (i : Fin n) :
    (Matrix.invariantFactor ((hnfSetEquivProd n hcop H).1.1)) i = Nat.gcd
      ((Matrix.invariantFactor H.1) i) a := by
  rw [HNFSet.invariantFactor_hnfSetEquivProd hcop H i,
    mul_comm ((Matrix.invariantFactor ((hnfSetEquivProd n hcop H).1.1)) i)]
  exact (Nat.gcd_mul_of_coprime_of_dvd
    (hcop.symm.coprime_dvd_left (hnfSet_invariantFactor_dvd_det _ i))
    (hnfSet_invariantFactor_dvd_det _ i)).symm
theorem HNFSet.invariantFactor_hnfSetEquivProd_snd {n a b : ℕ} (hcop : a.Coprime b)
    (H : HNFSet n (a * b)) (i : Fin n) :
    (Matrix.invariantFactor ((hnfSetEquivProd n hcop H).2.1)) i = Nat.gcd
      ((Matrix.invariantFactor H.1) i) b := by
  rw [HNFSet.invariantFactor_hnfSetEquivProd hcop H i]
  exact (Nat.gcd_mul_of_coprime_of_dvd
    (hcop.coprime_dvd_left (hnfSet_invariantFactor_dvd_det _ i))
    (hnfSet_invariantFactor_dvd_det _ i)).symm
/-- Componentwise invariant-factor CRT compatibility for `Matrix.hnfSetEquivPiOfPairwiseCoprime`.
-/
theorem HNFSet.invariantFactor_hnfSetEquivPi {n : ℕ} {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on q)) (H : HNFSet n (∏ i, q i)) (k : ι) (i : Fin n) :
    (Matrix.invariantFactor ((hnfSetEquivPiOfPairwiseCoprime n q hcop H k).1)) i =
      Nat.gcd ((Matrix.invariantFactor H.1) i) (q k) := by
  classical
  have hsplit : ∏ i, q i = q k * ∏ j ∈ Finset.univ.erase k, q j :=
    (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ k)).symm
  have hcop_k : (q k).Coprime (∏ j ∈ Finset.univ.erase k, q j) :=
    Nat.Coprime.prod_right fun _ hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
  have hmat : (hnfSetEquivPiOfPairwiseCoprime n q hcop H k).1 =
      (hnfSetEquivProd n hcop_k (HNFSet.congr n hsplit H)).1.1 := by
    apply IsRowHNF.eq_of_rowLattice_eq (hnfSetEquivPiOfPairwiseCoprime n q hcop H k).isRowHNF
      (hnfSetEquivProd n _ (HNFSet.congr n _ H)).1.isRowHNF
    rw [rowLattice_hnfSetEquivPiOfPairwiseCoprime_apply, rowLattice_hnfSetEquivProd_fst,
      HNFSet.coe_congr]
  have h1 := HNFSet.invariantFactor_hnfSetEquivProd_fst hcop_k (HNFSet.congr n hsplit H) i
  rwa [← hmat] at h1
/-- General finite-product CRT bijection for `Matrix.HNFInvFactorSet` along pairwise coprime
invariant-factor tuples. -/
noncomputable def hnfInvFactorSetEquivPiOfPairwiseCoprime {n : ℕ} {ι : Type*} [Fintype ι]
    (d : ι → Fin n → ℕ) (hcop : Pairwise (Nat.Coprime on fun k ↦ ∏ i, d k i)) :
    HNFInvFactorSet n (fun i ↦ ∏ k, d k i) ≃ ∀ k : ι, HNFInvFactorSet n (d k) where
  toFun H k :=
    let q : ι → ℕ := fun t ↦ ∏ i, d t i; let H' := HNFSet.congr n Finset.prod_comm H.1
    ⟨hnfSetEquivPiOfPairwiseCoprime n q hcop H' k, fun i ↦ by
      classical
      rw [HNFSet.invariantFactor_hnfSetEquivPi q hcop H' k i]
      have hcop_rest : (∏ t ∈ Finset.univ.erase k, d t i).Coprime (q k) :=
        Nat.Coprime.prod_left fun t ht ↦ (hcop (Finset.ne_of_mem_erase ht)).coprime_dvd_left
          (Finset.dvd_prod_of_mem (d t) (Finset.mem_univ i))
      change Nat.gcd ((Matrix.invariantFactor H.1.1) i) (q k) = d k i
      have hi := H.2 i; dsimp only at hi; rw [hi,
        ← Finset.prod_erase_mul Finset.univ (fun t ↦ d t i) (Finset.mem_univ k)]
      exact Nat.gcd_mul_of_coprime_of_dvd hcop_rest (Finset.dvd_prod_of_mem (d k) (mem_univ i))⟩
  invFun f :=
    let q : ι → ℕ := fun t ↦ ∏ i, d t i
    let H := (hnfSetEquivPiOfPairwiseCoprime n q hcop).symm (fun k ↦ (f k).1)
    ⟨HNFSet.congr n Finset.prod_comm H, fun i ↦ by
      have hcomp : ∀ k : ι, Nat.gcd ((Matrix.invariantFactor H.1) i) (q k) = d k i := fun k ↦ by
        rw [← HNFSet.invariantFactor_hnfSetEquivPi q hcop H k i, congrFun
          ((hnfSetEquivPiOfPairwiseCoprime n q hcop).apply_symm_apply (fun t ↦ (f t).1)) k,
          (f k).2 i]
      rw [show (Matrix.invariantFactor ((HNFSet.congr n Finset.prod_comm H).1)) i =
        (Matrix.invariantFactor H.1) i
        from rfl, ← Nat.gcd_eq_left (hnfSet_invariantFactor_dvd_det H i),
        nat_gcd_prod_of_pairwise_coprime _ q hcop Finset.univ]
      exact Finset.prod_congr rfl fun k _ ↦ hcomp k⟩
  left_inv H := HNFInvFactorSet.ext <| HNFSet.ext <| by
    dsimp only; exact congrArg (fun x : HNFSet n (∏ t, ∏ _, d t _) ↦ x.1)
      ((hnfSetEquivPiOfPairwiseCoprime n (fun t ↦ ∏ i, d t i) hcop).symm_apply_apply
        (HNFSet.congr n Finset.prod_comm H.1))
  right_inv f := funext fun k ↦ HNFInvFactorSet.ext <| HNFSet.ext <| by
    dsimp only; exact congrArg (fun x : HNFSet n (∏ _, d k _) ↦ x.1)
      (congrFun ((hnfSetEquivPiOfPairwiseCoprime n (fun t ↦ ∏ i, d t i) hcop).apply_symm_apply
        (fun t ↦ (f t).1)) k)
/-- Binary CRT bijection for `Matrix.HNFInvFactorSet` along coprime invariant-factor tuples. -/
noncomputable def hnfInvFactorSetEquivProd {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (hcop : (∏ i, d₁ i).Coprime (∏ i, d₂ i)) :
    HNFInvFactorSet n (fun i ↦ d₁ i * d₂ i) ≃ HNFInvFactorSet n d₁ × HNFInvFactorSet n d₂ where
  toFun H :=
    let H' := HNFSet.congr n Finset.prod_mul_distrib H.1
    (⟨(hnfSetEquivProd n hcop H').1, fun i ↦ by
        rw [HNFSet.invariantFactor_hnfSetEquivProd_fst, HNFSet.coe_congr, H.2 i]
        dsimp only; rw [mul_comm (d₁ i)]
        exact Nat.gcd_mul_of_coprime_of_dvd
          (hcop.symm.coprime_dvd_left (Finset.dvd_prod_of_mem d₂ (mem_univ i)))
          (Finset.dvd_prod_of_mem d₁ (mem_univ i))⟩,
     ⟨(hnfSetEquivProd n hcop H').2, fun i ↦ by
        rw [HNFSet.invariantFactor_hnfSetEquivProd_snd, HNFSet.coe_congr, H.2 i]
        exact Nat.gcd_mul_of_coprime_of_dvd
          (hcop.coprime_dvd_left (Finset.dvd_prod_of_mem d₁ (mem_univ i)))
          (Finset.dvd_prod_of_mem d₂ (mem_univ i))⟩)
  invFun p := ⟨HNFSet.congr n Finset.prod_mul_distrib.symm
      ((hnfSetEquivProd n hcop).symm (p.1.1, p.2.1)), fun i ↦ by
    have h := HNFSet.invariantFactor_hnfSetEquivProd hcop
      ((hnfSetEquivProd n hcop).symm (p.1.1, p.2.1)) i
    rwa [(hnfSetEquivProd n hcop).apply_symm_apply (p.1.1, p.2.1), p.1.2 i, p.2.2 i] at h⟩
  left_inv H := HNFInvFactorSet.ext <| HNFSet.ext <| by
    dsimp only; exact congrArg (fun x : HNFSet n ((∏ i, d₁ i) * ∏ i, d₂ i) ↦ x.1)
      ((hnfSetEquivProd n hcop).symm_apply_apply (HNFSet.congr n Finset.prod_mul_distrib H.1))
  right_inv p := by
    have hcc : HNFSet.congr n Finset.prod_mul_distrib
        (HNFSet.congr n Finset.prod_mul_distrib.symm
          ((hnfSetEquivProd n hcop).symm (p.1.1, p.2.1))) =
        (hnfSetEquivProd n hcop).symm (p.1.1, p.2.1) := HNFSet.ext rfl
    refine Prod.ext (HNFInvFactorSet.ext ?_) (HNFInvFactorSet.ext ?_) <;>
      dsimp only <;> rw [hcc, (hnfSetEquivProd n hcop).apply_symm_apply (p.1.1, p.2.1)]
end InvariantFactorCRT
end Matrix
namespace ZLattice
open _root_.ZLattice
section InvFactorClassCRT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Transport `ZLattice.InvFactorClass` along an equality of invariant-factor tuples. -/
def invFactorClassCongr (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {d₁ d₂ : Fin (Module.finrank ℝ E) → ℕ} (h : d₁ = d₂) :
    InvFactorClass Λ d₁ ≃ InvFactorClass Λ d₂ where
  toFun S := ⟨S.1, S.2.trans h⟩; invFun S := ⟨S.1, S.2.trans h.symm⟩
  left_inv _ := InvFactorClass.ext rfl; right_inv _ := InvFactorClass.ext rfl
/-- Multiplicativity of `intInvFactorClassCount` for coprime invariant-factor tuples. -/
theorem intInvFactorClassCount_mul_of_coprime {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (hcop : (∏ i, d₁ i).Coprime (∏ i, d₂ i)) :
    intInvFactorClassCount (fun i ↦ d₁ i * d₂ i) =
      intInvFactorClassCount d₁ * intInvFactorClassCount d₂ := by
  rw [intInvFactorClassCount_def, intInvFactorClassCount_def, intInvFactorClassCount_def,
    Fintype.card_congr (Matrix.hnfInvFactorSetEquivProd hcop), Fintype.card_prod]
/-- Binary CRT bijection for `ZLattice.InvFactorClass` along coprime invariant-factor tuples. -/
noncomputable def invFactorClassEquivProd (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {d₁ d₂ : Fin (Module.finrank ℝ E) → ℕ}
    (hcop : (∏ i, d₁ i).Coprime (∏ i, d₂ i)) :
    InvFactorClass Λ (fun i ↦ d₁ i * d₂ i) ≃ InvFactorClass Λ d₁ × InvFactorClass Λ d₂ :=
  let b := canonicalBasis Λ
  (invFactorClassEquivHNFInvFactorSet b _).trans <| (Matrix.hnfInvFactorSetEquivProd hcop).trans <|
    (invFactorClassEquivHNFInvFactorSet b d₁).symm.prodCongr
      (invFactorClassEquivHNFInvFactorSet b d₂).symm
/-- Multiplicativity of `invFactorClassCount` for coprime invariant-factor tuples. -/
theorem invFactorClassCount_mul_of_coprime (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {d₁ d₂ : Fin (Module.finrank ℝ E) → ℕ}
    (hcop : (∏ i, d₁ i).Coprime (∏ i, d₂ i)) :
    invFactorClassCount Λ (fun i ↦ d₁ i * d₂ i) =
      invFactorClassCount Λ d₁ * invFactorClassCount Λ d₂ := by
  rw [invFactorClassCount_def, invFactorClassCount_def, invFactorClassCount_def,
    Fintype.card_congr (invFactorClassEquivProd Λ hcop), Fintype.card_prod]
/-- Invariant-factor compatibility for `Sublattice.coprimeComponent`:
`(S.coprimeComponent m₁).invariantFactor i = Nat.gcd (S.invariantFactor i) m₁`. -/
theorem Sublattice.invariantFactor_coprimeComponent {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (S : Sublattice Λ) {m₁ m₂ : ℕ} (hm₁₂ : S.index = m₁ * m₂)
    (hcop : m₁.Coprime m₂) (i : Fin (Module.finrank ℝ E)) :
    (S.coprimeComponent m₁).invariantFactor i = Nat.gcd (S.invariantFactor i) m₁ := by
  let b := canonicalBasis Λ; let H := sublatticeEquivHNF b (m₁ * m₂) ⟨S, hm₁₂⟩
  have hS : (Matrix.invariantFactor H.1) i = S.invariantFactor i :=
    Sublattice.invariantFactor_eq_of_rowLattice_eq b rfl
      (rowLattice_sublatticeEquivHNF b (m₁ * m₂) ⟨S, hm₁₂⟩) i
  let H₁ := (Matrix.hnfSetEquivProd (Module.finrank ℝ E) hcop H).1
  have hrow₁ : (Matrix.rowLattice H₁.1) = ((S.coprimeComponent m₁).toSubmodule.comap Λ.subtype).map
      (b.equivFun : Λ →ₗ[ℤ] (Fin (Module.finrank ℝ E) → ℤ)) := by
    rw [Matrix.rowLattice_hnfSetEquivProd_fst hcop H, rowLattice_sublatticeEquivHNF b (m₁ * m₂),
      Sublattice.comap_coprimeComponent, Submodule.map_sup, Sublattice.map_equivFun_smul_top b m₁]
  have hinv₁ := Sublattice.invariantFactor_eq_of_rowLattice_eq b rfl hrow₁ i
  change (Matrix.invariantFactor H₁.1) i = (S.coprimeComponent m₁).invariantFactor i at hinv₁
  rw [← hinv₁, ← hS]; exact Matrix.HNFSet.invariantFactor_hnfSetEquivProd_fst hcop H i
/-- Product decomposition of `S.invariantFactor` across coprime components. -/
theorem Sublattice.invariantFactor_eq_mul_coprimeComponent {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (S : Sublattice Λ) {m₁ m₂ : ℕ} (hm₁₂ : S.index = m₁ * m₂)
    (hcop : m₁.Coprime m₂) (i : Fin (Module.finrank ℝ E)) : S.invariantFactor i =
      (S.coprimeComponent m₁).invariantFactor i * (S.coprimeComponent m₂).invariantFactor i := by
  rw [S.invariantFactor_coprimeComponent hm₁₂ hcop i,
    S.invariantFactor_coprimeComponent (hm₁₂.trans (mul_comm m₁ m₂)) hcop.symm i]
  have hdvd : S.invariantFactor i ∣ m₁ * m₂ :=
    (hm₁₂ ▸ S.prod_invariantFactor_eq_index) ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hdvd).symm
/-- Extract the `p`-adic partition tuple `i ↦ (d i).factorization p` from a positive divisibility
chain `d` with `∏ i, d i = m`. -/
def invFactorPartitionTuple {n m : ℕ} (d : Fin n → ℕ) (hd_pos : ∀ i, 0 < d i)
    (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) (hm : ∏ i, d i = m) (p : ℕ) :
    PartitionTuple n (m.factorization p) :=
  ⟨fun i ↦ (d i).factorization p,
    ⟨fun i j hij ↦ (Nat.factorization_le_iff_dvd (hd_pos i).ne' (hd_pos j).ne').mpr (hd_dvd hij) p,
     by rw [← hm, Nat.factorization_prod fun i _ ↦ (hd_pos i).ne']; simp⟩⟩
/-- Factor a positive tuple `d` with `∏ i, d i = m` as a product over `m.primeFactors`. -/
theorem prod_primeFactors_invFactorPartitionTuple {n m : ℕ} (d : Fin n → ℕ)
    (hd_pos : ∀ i, 0 < d i) (hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) (hm : ∏ i, d i = m) :
    d = fun i ↦ ∏ p : m.primeFactors,
      p.1 ^ invFactorPartitionTuple d hd_pos hd_dvd hm p.1 i := funext fun i ↦ by
  have hm0 : m ≠ 0 := hm ▸ (Finset.prod_pos fun j _ ↦ hd_pos j).ne'
  calc d i = ∏ p ∈ (d i).primeFactors, p ^ (d i).factorization p :=
        Nat.prod_primeFactors_pow_factorization (hd_pos i).ne'
    _ = ∏ p ∈ m.primeFactors, p ^ (d i).factorization p := Finset.prod_subset
        (Nat.primeFactors_mono (hm ▸ Finset.dvd_prod_of_mem d (mem_univ i)) hm0) fun p _ hp_not ↦ by
      have hfac : (d i).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
      simp [hfac]
    _ = ∏ p : m.primeFactors, p.1 ^ invFactorPartitionTuple d hd_pos hd_dvd hm p.1 i :=
        (Finset.prod_coe_sort m.primeFactors fun p ↦ p ^ (d i).factorization p).symm
/-- **Corollary 2.2 (prime-factors bijection)**: for a positive divisibility chain `d` with
`∏ i, d i = m`, `InvFactorClass Λ d ≃ ∀ p : m.primeFactors, PrimePowerClass Λ p.1 (α_p)`. -/
noncomputable def invFactorClassEquivPiPrimeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (d : Fin (Module.finrank ℝ E) → ℕ) (hd_pos : ∀ i, 0 < d i)
    (hd_dvd : ∀ ⦃i j : Fin (Module.finrank ℝ E)⦄, i ≤ j → d i ∣ d j) (hm : ∏ i, d i = m) :
    InvFactorClass Λ d ≃ ∀ p : m.primeFactors,
      PrimePowerClass Λ p.1 (invFactorPartitionTuple d hd_pos hd_dvd hm p.1) :=
  let b := canonicalBasis Λ
  let d_p : m.primeFactors → Fin (Module.finrank ℝ E) → ℕ :=
    fun p i ↦ p.1 ^ invFactorPartitionTuple d hd_pos hd_dvd hm p.1 i
  have hcop : Pairwise (Nat.Coprime on fun p : m.primeFactors ↦ ∏ i, d_p p i) :=
    fun p q hpq ↦ by
      change (∏ i, d_p p i).Coprime (∏ i, d_p q i)
      simp only [d_p, Finset.prod_pow_eq_pow_sum, (invFactorPartitionTuple _ _ _ _ _).sum_eq]
      exact m.pairwise_coprime_pow_primeFactors_factorization hpq
  (invFactorClassCongr Λ (prod_primeFactors_invFactorPartitionTuple d hd_pos hd_dvd hm)).trans <|
    (invFactorClassEquivHNFInvFactorSet b _).trans <|
      (Matrix.hnfInvFactorSetEquivPiOfPairwiseCoprime d_p hcop).trans
        (Equiv.piCongrRight fun p ↦ (invFactorClassEquivHNFInvFactorSet b (d_p p)).symm)
/-- **Corollary 2.2 (prime-factors count formula)**:
`invFactorClassCount Λ d = ∏ p ∈ m.primeFactors, primePowerClassCount Λ p (α_p)`. -/
theorem invFactorClassCount_eq_prod_primeFactors (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {m : ℕ} (d : Fin (Module.finrank ℝ E) → ℕ) (hd_pos : ∀ i, 0 < d i)
    (hd_dvd : ∀ ⦃i j : Fin (Module.finrank ℝ E)⦄, i ≤ j → d i ∣ d j) (hm : ∏ i, d i = m) :
    invFactorClassCount Λ d = ∏ p ∈ m.primeFactors,
      primePowerClassCount Λ p (invFactorPartitionTuple d hd_pos hd_dvd hm p) := by
  rw [invFactorClassCount_def, Fintype.card_congr
    (invFactorClassEquivPiPrimeFactors Λ d hd_pos hd_dvd hm), Fintype.card_pi]
  simp only [primePowerClassCount_eq_card]; exact Finset.prod_coe_sort m.primeFactors fun p ↦
    Fintype.card (PrimePowerClass Λ p (invFactorPartitionTuple d hd_pos hd_dvd hm p))
private lemma pairwise_coprime_prod_partitionTuple {n l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ}
    (α : ∀ k : Fin l, PartitionTuple n (r k)) :
    Pairwise (Nat.Coprime on fun k : Fin l ↦ ∏ i, p k ^ α k i) := by
  intro k₁ k₂ hk; change (∏ i, p k₁ ^ α k₁ i).Coprime (∏ i, p k₂ ^ α k₂ i)
  simp only [Finset.prod_pow_eq_pow_sum, (α _).sum_eq]
  exact ((Nat.coprime_primes (hp k₁) (hp k₂)).mpr (hinj.ne hk)).pow _ _
/-- **Corollary 2.2 (distinct-primes bijection)**: for `d i = ∏ k : Fin l, p k ^ α k i` with
distinct primes `p` and `α k : PartitionTuple (finrank ℝ E) (r k)`,
`InvFactorClass Λ d ≃ ∀ k : Fin l, PrimePowerClass Λ (p k) (α k)`. -/
noncomputable def invFactorClassEquivPiDistinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ}
    (α : ∀ k : Fin l, PartitionTuple (Module.finrank ℝ E) (r k))
    (d : Fin (Module.finrank ℝ E) → ℕ) (hd : ∀ i, d i = ∏ k : Fin l, p k ^ α k i) :
    InvFactorClass Λ d ≃ ∀ k : Fin l, PrimePowerClass Λ (p k) (α k) :=
  let b := canonicalBasis Λ
  (invFactorClassCongr Λ (funext hd)).trans <| (invFactorClassEquivHNFInvFactorSet b _).trans <|
    (Matrix.hnfInvFactorSetEquivPiOfPairwiseCoprime (fun k i ↦ p k ^ α k i)
      (by exact pairwise_coprime_prod_partitionTuple hp hinj α)).trans
      (Equiv.piCongrRight fun k ↦ (invFactorClassEquivHNFInvFactorSet b _).symm)
/-- **Corollary 2.2 (distinct-primes count formula)**:
`invFactorClassCount Λ d = ∏ k : Fin l, primePowerClassCount Λ (p k) (α k)`. -/
theorem invFactorClassCount_eq_prod_distinctPrimes (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {l : ℕ} {p : Fin l → ℕ} (hp : ∀ k, (p k).Prime)
    (hinj : Function.Injective p) {r : Fin l → ℕ}
    (α : ∀ k : Fin l, PartitionTuple (Module.finrank ℝ E) (r k))
    (d : Fin (Module.finrank ℝ E) → ℕ) (hd : ∀ i, d i = ∏ k : Fin l, p k ^ α k i) :
    invFactorClassCount Λ d = ∏ k : Fin l, primePowerClassCount Λ (p k) (α k) := by
  rw [invFactorClassCount_def, Fintype.card_congr
    (invFactorClassEquivPiDistinctPrimes Λ hp hinj α d hd), Fintype.card_pi]; rfl
/-- Integer-matrix form of **Corollary 2.2**:
`intInvFactorClassCount d = ∏ k : Fin l, intPrimePowerClassCount (p k) (α k)`. -/
theorem intInvFactorClassCount_eq_prod_distinctPrimes {n l : ℕ} {p : Fin l → ℕ}
    (hp : ∀ k, (p k).Prime) (hinj : Function.Injective p) {r : Fin l → ℕ}
    (α : ∀ k : Fin l, PartitionTuple n (r k)) (d : Fin n → ℕ)
    (hd : ∀ i, d i = ∏ k : Fin l, p k ^ α k i) :
    intInvFactorClassCount d = ∏ k : Fin l, intPrimePowerClassCount (p k) (α k) := by
  rw [show d = fun i ↦ ∏ k : Fin l, p k ^ α k i from funext hd, intInvFactorClassCount_def,
    Fintype.card_congr (Matrix.hnfInvFactorSetEquivPiOfPairwiseCoprime (fun k i ↦ p k ^ α k i)
      (pairwise_coprime_prod_partitionTuple hp hinj α)), Fintype.card_pi]
  rfl
end InvFactorClassCRT
end ZLattice
end Papers.arxiv_2310_12519
