module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitong Wang, Chang Liu, Jun Zhao,
   "Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
   Computing and Communication Networks", arXiv:2312.06202 (v1),
   https://arxiv.org/abs/2312.06202v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06202.UserAssociation

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# User Association Surrogate, Appendix D Errata, and Alternating Subproblems

Formalizes Section IV-B (second half) and Appendix D (`\label{th5}`, lines 1011–1094, 1363–1416)
of Yitong Wang, Chang Liu, and Jun Zhao (`arXiv:2312.06202v1`) under standard Lean axioms.

## Main declarations

- Domain & auxiliaries: `assocConvexDomain`, `convex_assocConvexDomain`, `AssocAux`,
  `AssocShift`, `zeroAssocShift`.
- Printed Appendix D surrogate & erratum: `assocHatO`, `assocHatS`, `assocHatU`,
  `assocSurrogatePrinted`, `convexOn_assocSurrogatePrinted`,
  `exists_assocSurrogatePrinted_lt_assocCoupledObj`.
- Repaired exact surrogate & recovery: `assocHatX`, `assocSurrogateExact`,
  `convexOn_assocSurrogateExact`, `assocCoupledObj_le_assocSurrogateExact`, `exactOptimalAux`,
  `exactOptimalKappa`, `assocSurrogateExact_eq_assocCoupledObj_of_pos`.
- SBS surrogate, subproblem & alternating algorithms: `sbsConstraintSurrogate`,
  `convexOn_sbsConstraintSurrogate`, `sbs_capacity_of_sbsConstraintSurrogate_nonpos`,
  `sbsConstraintSurrogate_eq_of_pos`, `assocSubproblemFeasibleSet`,
  `convex_assocSubproblemFeasibleSet`, `assocSubproblemObj`, `convexOn_assocSubproblemObj`,
  `IsIntraAssocSeq`, `assocSubproblemObj_intraSeq_antitone`, `penalizedCoupledObj`,
  `IsInterAssocSeq`, `penalizedCoupledObj_interSeq_antitone`,
  `exists_heterogeneousEdgeNetwork_fin2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.06202v1`, lines 1011–1094,
1363–1416):

- Theorem 5 (`\label{theorem5}`, lines 1011–1029) & Appendix D (`\label{th5}`, lines 1363–1416):
  `assocConvexDomain`, `AssocAux`, `AssocShift`, `assocSurrogatePrinted`, `assocSurrogateExact`.
- Convexified SBS capacity constraint (`\label{userC3_1}`, line 1034): `sbsConstraintSurrogate`.
- Convexified subproblem (`\label{transformedproblem}`, lines 1041–1044):
  `assocSubproblemFeasibleSet`, `assocSubproblemObj`.
- Algorithms 5–6 (`\label{inter}`, lines 1050–1094): `IsInterAssocSeq`,
  `penalizedCoupledObj_interSeq_antitone`, `IsIntraAssocSeq`,
  `assocSubproblemObj_intraSeq_antitone`.

## Formalization Notes

1. In Appendix D (`\label{th5}`, lines 1368, 1375, 1381, 1397), the printed `\widetilde{O}_n`
   and `\widetilde{U}_n` omit the CPU-cycle factor `c_n` in the leading/`\widetilde{U}_n` terms,
   and `\widetilde{S}_n` omits the factor `\sum_j x_{j,m}`. While `assocSurrogatePrinted` is
   jointly convex (`convexOn_assocSurrogatePrinted`), it can strictly under-approximate
   `assocCoupledObj` on feasible allocations (`exists_assocSurrogatePrinted_lt_assocCoupledObj`).
   `assocSurrogateExact` restores `c_n` and introduces `assocHatX` (with auxiliary `kappa` and
   shift `bX`), proving joint convexity, global majorization, and exact interior recovery.
-/

public section
namespace Papers.arxiv_2312_06202
open Set Filter
open scoped Topology BigOperators

section ConvexDomainAndAux
variable {N : ℕ}
private lemma assocX_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) (m : Fin 2) :
    assocX (a • q₁ + b • q₂) n m = a * assocX q₁ n m + b * assocX q₂ n m := rfl
private lemma assocFl_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) :
    assocFl (a • q₁ + b • q₂) n = a * assocFl q₁ n + b * assocFl q₂ n := rfl
private lemma assocFs_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) :
    assocFs (a • q₁ + b • q₂) n = a * assocFs q₁ n + b * assocFs q₂ n := rfl
private lemma assocP_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) :
    assocP (a • q₁ + b • q₂) n = a * assocP q₁ n + b * assocP q₂ n := rfl
private lemma assocD_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) (m : Fin 2) :
    assocD (a • q₁ + b • q₂) n m = a * assocD q₁ n m + b * assocD q₂ n m := rfl
private lemma assocDPrime_comb (a b : ℝ) (q₁ q₂ : AssociationAllocation N) (n : Fin N) :
    assocDPrime (a • q₁ + b • q₂) n = a * assocDPrime q₁ n + b * assocDPrime q₂ n := rfl

/-- Continuous relaxed domain (before the SBS capacity constraint) for the user-association
subproblems. -/
def assocConvexDomain (net : HeterogeneousEdgeNetwork N) : Set (AssociationAllocation N) :=
  {q | (∀ n m, assocX q n m ∈ Icc 0 1) ∧ (∀ n, ∑ m, assocX q n m = 1) ∧
    (∀ n, assocFl q n ∈ Ioc 0 (net.fMax n)) ∧ (∀ n, 0 < assocFs q n) ∧
    (∀ n, assocP q n ∈ Ioc 0 (net.pMax n)) ∧ (∀ n m, assocD q n m ∈ Icc 0 (net.d n)) ∧
    (∀ n, assocDPrime q n ∈ Icc 0 (assocD q n 0))}
theorem assocConvexDomain_def (net : HeterogeneousEdgeNetwork N) : assocConvexDomain net =
    {q | (∀ n m, assocX q n m ∈ Icc 0 1) ∧ (∀ n, ∑ m, assocX q n m = 1) ∧
      (∀ n, assocFl q n ∈ Ioc 0 (net.fMax n)) ∧ (∀ n, 0 < assocFs q n) ∧
      (∀ n, assocP q n ∈ Ioc 0 (net.pMax n)) ∧ (∀ n m, assocD q n m ∈ Icc 0 (net.d n)) ∧
      (∀ n, assocDPrime q n ∈ Icc 0 (assocD q n 0))} := by rfl
@[simp, grind =] theorem mem_assocConvexDomain_iff (net : HeterogeneousEdgeNetwork N)
    (q : AssociationAllocation N) : q ∈ assocConvexDomain net ↔ (∀ n m, assocX q n m ∈ Icc 0 1) ∧
      (∀ n, ∑ m, assocX q n m = 1) ∧ (∀ n, assocFl q n ∈ Ioc 0 (net.fMax n)) ∧
      (∀ n, 0 < assocFs q n) ∧ (∀ n, assocP q n ∈ Ioc 0 (net.pMax n)) ∧
      (∀ n m, assocD q n m ∈ Icc 0 (net.d n)) ∧
      (∀ n, assocDPrime q n ∈ Icc 0 (assocD q n 0)) := by rfl
/-- Convexity of `assocConvexDomain net` in `AssociationAllocation N`. -/
theorem convex_assocConvexDomain (net : HeterogeneousEdgeNetwork N) :
    Convex ℝ (assocConvexDomain net) := by
  rintro q₁ h₁ q₂ h₂ a b ha hb hab
  rcases (mem_assocConvexDomain_iff net q₁).mp h₁ with ⟨hx₁, hs₁, hfl₁, hfs₁, hP₁, hd₁, hdp₁⟩
  rcases (mem_assocConvexDomain_iff net q₂).mp h₂ with ⟨hx₂, hs₂, hfl₂, hfs₂, hP₂, hd₂, hdp₂⟩
  refine (mem_assocConvexDomain_iff net _).mpr ⟨fun n m ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ ?_, fun n ↦ ?_, fun n m ↦ ?_, fun n ↦ ?_⟩
  · rw [assocX_comb]; exact convex_Icc (0 : ℝ) 1 (hx₁ n m) (hx₂ n m) ha hb hab
  · simp_rw [assocX_comb, Finset.sum_add_distrib, ← Finset.mul_sum, hs₁ n, hs₂ n]; linarith
  · rw [assocFl_comb]; exact convex_Ioc (0 : ℝ) (net.fMax n) (hfl₁ n) (hfl₂ n) ha hb hab
  · rw [assocFs_comb]; exact convex_Ioi (0 : ℝ) (hfs₁ n) (hfs₂ n) ha hb hab
  · rw [assocP_comb]; exact convex_Ioc (0 : ℝ) (net.pMax n) (hP₁ n) (hP₂ n) ha hb hab
  · rw [assocD_comb]; exact convex_Icc (0 : ℝ) (net.d n) (hd₁ n m) (hd₂ n m) ha hb hab
  · rw [assocDPrime_comb, assocD_comb]
    exact ⟨add_nonneg (mul_nonneg ha (hdp₁ n).1) (mul_nonneg hb (hdp₂ n).1), add_le_add
      (mul_le_mul_of_nonneg_left (hdp₁ n).2 ha) (mul_le_mul_of_nonneg_left (hdp₂ n).2 hb)⟩
/-- Auxiliary variable space `[α, β, γ, δ, ε, ζ, η, θ]` from Theorem 5. -/
@[ext] structure AssocAux (N : ℕ) where
  /-- Auxiliary variables `α, β, γ, δ` for `O_n` and `S_n`. -/
  (alpha beta gamma delta : Fin N → Fin 2 → ℝ)
  /-- Auxiliary variables `ε, ζ, η, θ` for `U_n` and `V_n`. -/
  (eps zeta eta theta : Fin N → ℝ)
/-- Shift constant space `[b, e, g, h, j, l, q, z]` from Theorem 5. -/
@[ext] structure AssocShift (N : ℕ) where
  /-- Shift constants `b, e, g, h` paired with `α, β, γ, δ`. -/
  (b e g h : Fin N → Fin 2 → ℝ)
  /-- Shift constants `j, l, q, z` paired with `ε, ζ, η, θ`. -/
  (j l q z : Fin N → ℝ)
/-- Zero shift constant vector in `AssocShift N`. -/
def zeroAssocShift : AssocShift N := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
theorem zeroAssocShift_def : (zeroAssocShift (N := N)) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem zeroAssocShift_b (n : Fin N) (m : Fin 2) :
    (zeroAssocShift (N := N)).b n m = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_e (n : Fin N) (m : Fin 2) :
    (zeroAssocShift (N := N)).e n m = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_g (n : Fin N) (m : Fin 2) :
    (zeroAssocShift (N := N)).g n m = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_h (n : Fin N) (m : Fin 2) :
    (zeroAssocShift (N := N)).h n m = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_j (n : Fin N) :
    (zeroAssocShift (N := N)).j n = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_l (n : Fin N) :
    (zeroAssocShift (N := N)).l n = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_q (n : Fin N) :
    (zeroAssocShift (N := N)).q n = 0 := by rw [zeroAssocShift_def]; rfl
@[simp, grind =] theorem zeroAssocShift_z (n : Fin N) :
    (zeroAssocShift (N := N)).z n = 0 := by rw [zeroAssocShift_def]; rfl
end ConvexDomainAndAux

section SurrogateComponentsAndPrinted
variable {N : ℕ} (net : HeterogeneousEdgeNetwork N)
/-- Inner surrogate `\widehat{O}_{n,m}` for `(w1/f_n^l + w2 k^l (f_n^l)^2) (d_n - d_{n,m})`. -/
noncomputable def assocHatO (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) (b e : ℝ) : ℝ :=
  updatedSurrogate (localCycleCost net · n) (fun q' ↦ net.d n - assocD q' n m) q b e
theorem assocHatO_def : assocHatO net = fun q n m b e ↦
    updatedSurrogate (localCycleCost net · n) (fun q' ↦ net.d n - assocD q' n m) q b e := by rfl
@[simp, grind =] theorem assocHatO_apply (q n m b e) : assocHatO net q n m b e =
    updatedSurrogate (localCycleCost net · n) (fun q' ↦ net.d n - assocD q' n m) q b e := by rfl
/-- Inner surrogate `\widehat{S}_{n,m}` for `userWirelessCost * d_{n,m}`. -/
noncomputable def assocHatS (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) (d h : ℝ) : ℝ :=
  updatedSurrogate (userWirelessCost net · n m) (assocD · n m) q d h
theorem assocHatS_def : assocHatS net = fun q n m d h ↦
    updatedSurrogate (userWirelessCost net · n m) (assocD · n m) q d h := by rfl
@[simp, grind =] theorem assocHatS_apply (q n m d h) : assocHatS net q n m d h =
    updatedSurrogate (userWirelessCost net · n m) (assocD · n m) q d h := by rfl
/-- Inner surrogate `\widehat{U}_n` for `(w1/f_n^s + w2 k^S (f_n^s)^2) (d_{n,0} - d'_{n,0})`. -/
noncomputable def assocHatU (q : AssociationAllocation N) (n : Fin N) (z l : ℝ) : ℝ :=
  updatedSurrogate (sbsCycleCost net · n) (fun q' ↦ assocD q' n 0 - assocDPrime q' n) q z l
theorem assocHatU_def : assocHatU net = fun q n z l ↦
    updatedSurrogate (sbsCycleCost net · n) (fun q' ↦ assocD q' n 0 - assocDPrime q' n) q z l := by
  rfl
@[simp, grind =] theorem assocHatU_apply (q n z l) : assocHatU net q n z l =
    updatedSurrogate (sbsCycleCost net · n) (fun q' ↦ assocD q' n 0 - assocDPrime q' n) q z l := by
  rfl
/-- Inner surrogate `\widehat{X}_{n,m}` decoupling `x_{n,m} (∑_j x_{j,m})`. -/
noncomputable def assocHatX (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) (k bX : ℝ) : ℝ :=
  updatedSurrogate (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) q k bX
theorem assocHatX_def : assocHatX (N := N) = fun q n m k b ↦
    updatedSurrogate (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) q k b := by rfl
@[simp, grind =] theorem assocHatX_apply (q : AssociationAllocation N) (n m k b) : assocHatX q n m
    k b = updatedSurrogate (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) q k b := by rfl
/-- Printed Appendix D surrogate `\widetilde{Q}_n` (`\label{th5}`, lines 1368–1413). -/
noncomputable def assocSurrogatePrinted (aux : AssocAux N) (sh : AssocShift N)
    (q : AssociationAllocation N) (n : Fin N) : ℝ :=
  (∑ m, ((assocHatO net q n m (aux.beta n m) (sh.e n m)) ^ 2 * (aux.alpha n m + sh.b n m) +
    (assocX q n m) ^ 2 * net.c n / (4 * (aux.alpha n m + sh.b n m)))) +
  (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m)) (assocX · n m) q
    (aux.gamma n m) (sh.g n m)) +
  updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q (aux.eps n)
    (sh.j n) +
  updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) * wiredMbsConst net n +
  updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
    (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0)
theorem assocSurrogatePrinted_def : assocSurrogatePrinted net = fun aux sh q n ↦
    (∑ m, ((assocHatO net q n m (aux.beta n m) (sh.e n m)) ^ 2 * (aux.alpha n m + sh.b n m) +
      (assocX q n m) ^ 2 * net.c n / (4 * (aux.alpha n m + sh.b n m)))) +
    (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m)) (assocX · n m) q
      (aux.gamma n m) (sh.g n m)) +
    updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q (aux.eps n)
      (sh.j n) +
    updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) *
      wiredMbsConst net n +
    updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
      (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by rfl
@[simp, grind =] theorem assocSurrogatePrinted_apply (aux sh q n) :
    assocSurrogatePrinted net aux sh q n =
      (∑ m, ((assocHatO net q n m (aux.beta n m) (sh.e n m)) ^ 2 * (aux.alpha n m + sh.b n m) +
        (assocX q n m) ^ 2 * net.c n / (4 * (aux.alpha n m + sh.b n m)))) +
      (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m)) (assocX · n m) q
        (aux.gamma n m) (sh.g n m)) +
      updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q (aux.eps n)
        (sh.j n) +
      updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) *
        wiredMbsConst net n +
      updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
        (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by
  rw [assocSurrogatePrinted_def]
/-- Repaired exact surrogate `\widetilde{Q}_n^{\mathrm{exact}}` restoring `c_n` in
`\widetilde{O}_n`, `\widetilde{U}_n` and decoupling `x_{n,m} (∑_j x_{j,m})` in
`\widetilde{S}_n`. -/
noncomputable def assocSurrogateExact (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ)
    (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (q : AssociationAllocation N) (n : Fin N) :
    ℝ :=
  (∑ m, net.c n * updatedSurrogate (assocHatO net · n m (aux.beta n m) (sh.e n m))
    (assocX · n m) q (aux.alpha n m) (sh.b n m)) +
  (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m))
    (assocHatX · n m (kappa n m) (bX n m)) q (aux.gamma n m) (sh.g n m)) +
  net.c n * updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q
    (aux.eps n) (sh.j n) +
  updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) * wiredMbsConst net n +
  updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
    (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0)
theorem assocSurrogateExact_def : assocSurrogateExact net = fun aux kappa sh bX q n ↦
    (∑ m, net.c n * updatedSurrogate (assocHatO net · n m (aux.beta n m) (sh.e n m))
      (assocX · n m) q (aux.alpha n m) (sh.b n m)) +
    (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m))
      (assocHatX · n m (kappa n m) (bX n m)) q (aux.gamma n m) (sh.g n m)) +
    net.c n * updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q
      (aux.eps n) (sh.j n) +
    updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) *
      wiredMbsConst net n +
    updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
      (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by rfl
@[simp, grind =] theorem assocSurrogateExact_apply (aux kappa sh bX q n) :
    assocSurrogateExact net aux kappa sh bX q n =
      (∑ m, net.c n * updatedSurrogate (assocHatO net · n m (aux.beta n m) (sh.e n m))
        (assocX · n m) q (aux.alpha n m) (sh.b n m)) +
      (∑ m, updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m))
        (assocHatX · n m (kappa n m) (bX n m)) q (aux.gamma n m) (sh.g n m)) +
      net.c n * updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n)) (assocX · n 0) q
        (aux.eps n) (sh.j n) +
      updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) *
        wiredMbsConst net n +
      updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
        (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0) := by
  rw [assocSurrogateExact_def]

section ComponentConvexity
private lemma assocFl_pos {q : AssociationAllocation N} (hq : q ∈ assocConvexDomain net)
    (n : Fin N) : 0 < assocFl q n := ((mem_assocConvexDomain_iff net q).mp hq).2.2.1 n |>.1
private lemma assocFs_pos {q : AssociationAllocation N} (hq : q ∈ assocConvexDomain net)
    (n : Fin N) : 0 < assocFs q n := ((mem_assocConvexDomain_iff net q).mp hq).2.2.2.1 n
private lemma assocP_pos {q : AssociationAllocation N} (hq : q ∈ assocConvexDomain net)
    (n : Fin N) : 0 < assocP q n := ((mem_assocConvexDomain_iff net q).mp hq).2.2.2.2.1 n |>.1
private lemma assocX_nonneg (q : AssociationAllocation N) (hq : q ∈ assocConvexDomain net)
    (n : Fin N) (m : Fin 2) : 0 ≤ assocX q n m :=
  (((mem_assocConvexDomain_iff net q).mp hq).1 n m).1
private lemma assocD_mem {q : AssociationAllocation N} (hq : q ∈ assocConvexDomain net)
    (n : Fin N) (m : Fin 2) : assocD q n m ∈ Icc 0 (net.d n) :=
  ((mem_assocConvexDomain_iff net q).mp hq).2.2.2.2.2.1 n m
private lemma assocDPrime_mem {q : AssociationAllocation N} (hq : q ∈ assocConvexDomain net)
    (n : Fin N) : assocDPrime q n ∈ Icc 0 (assocD q n 0) :=
  ((mem_assocConvexDomain_iff net q).mp hq).2.2.2.2.2.2 n
private lemma localCycleCost_pos {q : AssociationAllocation N} (hw1 : 0 < net.w1)
    (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) {n : Fin N} (hfl : 0 < assocFl q n) :
    0 < localCycleCost net q n := by positivity
private lemma sbsCycleCost_pos {q : AssociationAllocation N} (hw1 : 0 < net.w1)
    (hw2 : 0 ≤ net.w2) (hkS : 0 ≤ net.kSbs) {n : Fin N} (hfs : 0 < assocFs q n) :
    0 < sbsCycleCost net q n := by positivity
private lemma userWirelessCost_pos {q : AssociationAllocation N} (hw1 : 0 < net.w1)
    (hw2 : 0 ≤ net.w2) {n : Fin N} {m : Fin 2} (hB : 0 < net.B m) (hH : 0 < net.H n m)
    (hs : 0 < net.sigmaSq) (hP : 0 < assocP q n) : 0 < userWirelessCost net q n m := by
  have hw : userWirelessCost net q n m = (net.w1 + net.w2 * assocP q n) /
      (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq)) :=
    wirelessFactor_apply _ _ _ _ _ _
  have hlog : 0 < Real.log (1 + assocP q n * net.H n m / net.sigmaSq) :=
    Real.log_pos (by linarith [show 0 < assocP q n * net.H n m / net.sigmaSq by positivity])
  rw [hw]; exact div_pos (add_pos_of_pos_of_nonneg hw1 (mul_nonneg hw2 hP.le)) (mul_pos hB hlog)
private lemma updatedSurrogate_nonneg {E : Type*} (A B : E → ℝ) (q : E) {y c : ℝ}
    (hyc : 0 < y + c) : 0 ≤ updatedSurrogate A B q y c := by
  rw [updatedSurrogate_apply]; positivity
private lemma updatedSurrogate_pos_zero {E : Type*} (A B : E → ℝ) (q : E) {y : ℝ}
    (hA : 0 < A q) (hy : 0 < y) : 0 < updatedSurrogate A B q y 0 := by
  rw [updatedSurrogate_apply, add_zero]
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hA) hy) (by positivity)
private lemma convexOn_aff {X : Set (AssociationAllocation N)} (hX : Convex ℝ X)
    (f : AssociationAllocation N → ℝ)
    (hlin : ∀ q₁ q₂ a b, f (a • q₁ + b • q₂) = a * f q₁ + b * f q₂) : ConvexOn ℝ X f :=
  ⟨hX, fun q₁ _ q₂ _ a b _ _ _ ↦ by simp only [smul_eq_mul, hlin]; rfl⟩
private lemma convexOn_cycleCost_proj {w1 w2 k : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hk : 0 ≤ k)
    {X : Set (AssociationAllocation N)} (hX : Convex ℝ X) (proj : AssociationAllocation N → ℝ)
    (hlin : ∀ q₁ q₂ a b, proj (a • q₁ + b • q₂) = a * proj q₁ + b * proj q₂)
    (hpos : ∀ q ∈ X, 0 < proj q) :
    ConvexOn ℝ X (fun q ↦ w1 / proj q + w2 * k * (proj q) ^ 2) := by
  have hinv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun f : ℝ ↦ f⁻¹) := by
    simpa [zpow_neg_one] using (convexOn_zpow (𝕜 := ℝ) (-1))
  refine ⟨hX, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; have hp₁ := hpos q₁ hq₁; have hp₂ := hpos q₂ hq₂
  have h1 := hinv.2 hp₁ hp₂ ha hb hab
  have h2 := (convexOn_pow (𝕜 := ℝ) 2).2 hp₁.le hp₂.le ha hb hab
  simp only [smul_eq_mul] at h1 h2; rw [hlin]
  have h1' := mul_le_mul_of_nonneg_left h1 hw1
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw2 hk)
  simp only [div_eq_mul_inv]; linarith
private lemma convexOn_assocHatO (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal)
    (n : Fin N) (m : Fin 2) {b e : ℝ} (hbe : 0 < b + e) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocHatO net q n m b e) := by
  have hX := convex_assocConvexDomain net
  refine (convexOn_updatedSurrogate_x (convexOn_cycleCost_proj hw1 hw2 hkL hX (assocFl · n)
      (fun q₁ q₂ a b ↦ assocFl_comb a b q₁ q₂ n) (fun q hq ↦ assocFl_pos net hq n))
    (fun q hq ↦ by have h := assocFl_pos net hq n; positivity)
    ⟨hX, fun q₁ _ q₂ _ a b _ _ hab ↦ by
      simp only [smul_eq_mul, assocD_comb]; linear_combination net.d n * hab.symm⟩
    (fun q hq ↦ sub_nonneg.mpr (assocD_mem net hq n m).2) hbe).congr fun _ _ ↦ by simp
private lemma convexOn_assocHatS (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (n : Fin N) (m : Fin 2)
    (hB : 0 < net.B m) (hH : 0 < net.H n m) (hsigma : 0 < net.sigmaSq)
    {d h : ℝ} (hdh : 0 < d + h) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocHatS net q n m d h) := by
  have hX := convex_assocConvexDomain net
  have hwsq := convexOn_wirelessFactor_sq hw1 hw2 hB hH hsigma
  have hA_sq : ConvexOn ℝ (assocConvexDomain net) (fun q ↦ (userWirelessCost net q n m) ^ 2) :=
    ⟨hX, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
      have hcv := hwsq.2 (assocP_pos net hq₁ n) (assocP_pos net hq₂ n) ha hb hab
      simp only [smul_eq_mul] at hcv ⊢; rwa [← assocP_comb] at hcv⟩
  have hD := convexOn_aff hX (assocD · n m) (fun q₁ q₂ a b ↦ assocD_comb a b q₁ q₂ n m)
  refine ((hA_sq.smul hdh.le).add ((convexOn_sq_of_convexOn_nonneg hD
    fun q hq ↦ (assocD_mem net hq n m).1).smul (by positivity : 0 ≤ (4 * (d + h))⁻¹))).congr
    fun q _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, assocHatS_apply, updatedSurrogate_apply, div_eq_mul_inv]
  ring
private lemma convexOn_assocHatU (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkS : 0 ≤ net.kSbs)
    (n : Fin N) {z l : ℝ} (hzl : 0 < z + l) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocHatU net q n z l) := by
  have hX := convex_assocConvexDomain net
  refine (convexOn_updatedSurrogate_x (convexOn_cycleCost_proj hw1 hw2 hkS hX (assocFs · n)
      (fun q₁ q₂ a b ↦ assocFs_comb a b q₁ q₂ n) (fun q hq ↦ assocFs_pos net hq n))
    (fun q hq ↦ by have h := assocFs_pos net hq n; positivity)
    (convexOn_aff hX _ fun q₁ q₂ a b ↦ by rw [assocD_comb, assocDPrime_comb]; ring)
    (fun q hq ↦ sub_nonneg.mpr (assocDPrime_mem net hq n).2) hzl).congr fun _ _ ↦ by simp
private lemma convexOn_assocHatX (n : Fin N) (m : Fin 2) {k bX : ℝ} (hkb : 0 < k + bX) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocHatX q n m k bX) := by
  have hX := convex_assocConvexDomain net
  have hA := convexOn_aff hX (fun q ↦ ∑ j, assocX q j m) fun q₁ q₂ a b ↦ by
    simp_rw [assocX_comb, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (convexOn_updatedSurrogate_x hA
    (fun q hq ↦ Finset.sum_nonneg fun j _ ↦ assocX_nonneg net q hq j m)
    (convexOn_aff hX (assocX · n m) (fun q₁ q₂ a b ↦ assocX_comb a b q₁ q₂ n m))
    (fun q hq ↦ assocX_nonneg net q hq n m) hkb).congr fun _ _ ↦ by simp
private lemma convexOn_assocX_proj (n : Fin N) (m : Fin 2) :
    ConvexOn ℝ (assocConvexDomain net) (assocX · n m) :=
  convexOn_aff (convex_assocConvexDomain net) _ (fun q₁ q₂ a b ↦ assocX_comb a b q₁ q₂ n m)
private lemma wiredMbsConst_nonneg_at (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkM : 0 ≤ net.kMbs)
    (hPbar : 0 ≤ net.Pbar) (hr0 : 0 < net.r0) (hf0 : 0 < net.f0) {n : Fin N} (hc : 0 ≤ net.c n) :
    0 ≤ wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0 ∧
      0 ≤ wiredMbsConst net n := by
  have h1 : 0 ≤ (net.w1 / net.f0 + net.w2 * net.kMbs * net.f0 ^ 2) * net.c n := by positivity
  have h2 : 0 ≤ (net.w1 + net.w2 * net.Pbar) / net.r0 := by positivity
  rw [wiredMbsConst_apply]; exact ⟨by linarith, by linarith⟩
private lemma convexOn_assocTerms_V (aux : AssocAux N) (sh : AssocShift N) (n : Fin N)
    (hC1 : 0 ≤ wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0)
    (hC2 : 0 ≤ wiredMbsConst net n) (heq : 0 < aux.eta n + sh.q n)
    (htz : 0 < aux.theta n + sh.z n) : ConvexOn ℝ (assocConvexDomain net) (fun q ↦
      updatedSurrogate (assocDPrime · n) (assocX · n 0) q (aux.eta n) (sh.q n) *
        wiredMbsConst net n +
      updatedSurrogate (assocD · n 1) (assocX · n 1) q (aux.theta n) (sh.z n) *
        (wiredMbsConst net n - (net.w1 + net.w2 * net.Pbar) / net.r0)) := by
  have hX := convex_assocConvexDomain net
  have hV1 := (convexOn_updatedSurrogate_x
    (convexOn_aff hX (assocDPrime · n) (fun q₁ q₂ a b ↦ assocDPrime_comb a b q₁ q₂ n))
    (fun q hq ↦ (assocDPrime_mem net hq n).1) (convexOn_assocX_proj net n 0)
    (fun q hq ↦ assocX_nonneg net q hq n 0) heq).smul hC2
  have hV2 := (convexOn_updatedSurrogate_x
    (convexOn_aff hX (assocD · n 1) (fun q₁ q₂ a b ↦ assocD_comb a b q₁ q₂ n 1))
    (fun q hq ↦ (assocD_mem net hq n 1).1) (convexOn_assocX_proj net n 1)
    (fun q hq ↦ assocX_nonneg net q hq n 1) htz).smul hC1
  exact (hV1.add hV2).congr fun _ _ ↦ by simp only [Pi.add_apply, smul_eq_mul]; ring
end ComponentConvexity

/-- Joint convexity of the printed Appendix D surrogate on `assocConvexDomain net`. -/
theorem convexOn_assocSurrogatePrinted (aux : AssocAux N) (sh : AssocShift N) (n : Fin N)
    (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) (hkS : 0 ≤ net.kSbs)
    (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar) (hr0 : 0 < net.r0) (hf0 : 0 < net.f0)
    (hc : 0 ≤ net.c n) (hB : ∀ m, 0 < net.B m) (hH : ∀ m, 0 < net.H n m)
    (hsigma : 0 < net.sigmaSq)
    (hab : ∀ m, 0 < aux.alpha n m + sh.b n m) (hbe : ∀ m, 0 < aux.beta n m + sh.e n m)
    (hgg : ∀ m, 0 < aux.gamma n m + sh.g n m) (hdh : ∀ m, 0 < aux.delta n m + sh.h n m)
    (hej : 0 < aux.eps n + sh.j n) (hzl : 0 < aux.zeta n + sh.l n)
    (heq : 0 < aux.eta n + sh.q n) (htz : 0 < aux.theta n + sh.z n) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocSurrogatePrinted net aux sh q n) := by
  have hX := convex_assocConvexDomain net
  have hO1 := convexOn_finset_sum Finset.univ hX fun m _ ↦
    (convexOn_sq_of_convexOn_nonneg (convexOn_assocHatO net hw1 hw2 hkL n m (hbe m))
      fun q _ ↦ assocHatO_apply net q n m _ _ ▸ updatedSurrogate_nonneg _ _ _ (hbe m)).smul
      (hab m).le
  have hO2 := convexOn_finset_sum Finset.univ hX fun m _ ↦
    (convexOn_sq_of_convexOn_nonneg (convexOn_assocX_proj net n m)
      fun q hq ↦ assocX_nonneg net q hq n m).smul
      (by have := hab m; positivity : 0 ≤ net.c n / (4 * (aux.alpha n m + sh.b n m)))
  have hS := convexOn_finset_sum Finset.univ hX fun m _ ↦ convexOn_updatedSurrogate_x
    (convexOn_assocHatS net hw1 hw2 n m (hB m) (hH m) hsigma (hdh m))
    (fun q _ ↦ assocHatS_apply net q n m _ _ ▸ updatedSurrogate_nonneg _ _ _ (hdh m))
    (convexOn_assocX_proj net n m) (fun q hq ↦ assocX_nonneg net q hq n m) (hgg m)
  have hU := convexOn_updatedSurrogate_x (convexOn_assocHatU net hw1 hw2 hkS n hzl)
    (fun q _ ↦ assocHatU_apply net q n _ _ ▸ updatedSurrogate_nonneg _ _ _ hzl)
    (convexOn_assocX_proj net n 0) (fun q hq ↦ assocX_nonneg net q hq n 0) hej
  have hC := wiredMbsConst_nonneg_at net hw1 hw2 hkM hPbar hr0 hf0 hc
  exact ((((hO1.add hO2).add hS).add hU).add
    (convexOn_assocTerms_V net aux sh n hC.1 hC.2 heq htz)).congr fun q _ ↦ by
      simp only [Pi.add_apply, smul_eq_mul, assocSurrogatePrinted_apply]
      have hO : (∑ m, (aux.alpha n m + sh.b n m) *
            (assocHatO net q n m (aux.beta n m) (sh.e n m)) ^ 2) +
          (∑ m, net.c n / (4 * (aux.alpha n m + sh.b n m)) * (assocX q n m) ^ 2) =
          ∑ m, ((assocHatO net q n m (aux.beta n m) (sh.e n m)) ^ 2 * (aux.alpha n m + sh.b n m) +
            (assocX q n m) ^ 2 * net.c n / (4 * (aux.alpha n m + sh.b n m))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      linarith [hO]

private noncomputable def witnessNet : HeterogeneousEdgeNetwork 2 :=
  ⟨![3, 3], ![16, 16], ![1, 1], ![1, 1], fun _ _ ↦ 1, fun _ ↦ 1 / Real.log 2,
   1, 1, 1, 1, 1, 1, 1, 10, 1, 1⟩
private noncomputable def witnessQBin : AssociationAllocation 2 :=
  (![![1, 0], ![0, 1]], ![1, 1], ![1, 1], ![1, 1], fun _ _ ↦ 1, ![1 / 2, 1 / 2])
private noncomputable def witnessAux : AssocAux 2 :=
  ⟨fun n m ↦ if n = m then 2 else 0, fun _ _ ↦ 1 / 2,
   fun n m ↦ if n = m then 1 / 4 else 0, fun _ _ ↦ 1 / 4,
   ![1 / 2, 0], ![1 / 8, 1 / 8], ![1, 0], ![0, 1 / 2]⟩
private noncomputable def witnessSh : AssocShift 2 :=
  ⟨fun n m ↦ if n = m then 0 else 1 / 16, fun _ _ ↦ 0,
   fun n m ↦ if n = m then 0 else 1 / 16, fun _ _ ↦ 0,
   ![0, 1 / 16], ![0, 0], ![0, 1 / 16], ![1 / 16, 0]⟩
private lemma witnessNet_pos : (0 : ℝ) < witnessNet.w1 ∧ (0 : ℝ) < witnessNet.w2 ∧
    (∀ n, 1 < witnessNet.c n) ∧ (∀ m, 0 < witnessNet.B m) ∧ (∀ n m, 0 < witnessNet.H n m) :=
  ⟨by norm_num [witnessNet], by norm_num [witnessNet],
   fun n ↦ by fin_cases n <;> norm_num [witnessNet],
   fun _ ↦ div_pos one_pos (Real.log_pos (by norm_num)), fun _ _ ↦ zero_lt_one⟩
private lemma witnessNet_allPos : (∀ n, 0 < witnessNet.d n) ∧
    (∀ n, 0 < witnessNet.fMax n) ∧ (∀ n, 0 < witnessNet.pMax n) ∧
    (0 : ℝ) < witnessNet.sigmaSq ∧ (0 : ℝ) < witnessNet.r0 ∧ (0 : ℝ) < witnessNet.f0 ∧
    (0 : ℝ) < witnessNet.Pbar ∧ (0 : ℝ) < witnessNet.kLocal ∧ (0 : ℝ) < witnessNet.kSbs ∧
    (0 : ℝ) < witnessNet.kMbs ∧ (0 : ℝ) < witnessNet.fSbsMax :=
  ⟨fun n ↦ by fin_cases n <;> norm_num [witnessNet],
   fun n ↦ by fin_cases n <;> norm_num [witnessNet],
   fun n ↦ by fin_cases n <;> norm_num [witnessNet],
   by norm_num [witnessNet], by norm_num [witnessNet], by norm_num [witnessNet],
   by norm_num [witnessNet], by norm_num [witnessNet], by norm_num [witnessNet],
   by norm_num [witnessNet], by norm_num [witnessNet]⟩
private lemma witnessQBin_x (n m : Fin 2) :
    assocX witnessQBin n m = if n = m then 1 else 0 := by fin_cases n <;> fin_cases m <;> rfl
private lemma witnessQBin_d (n m : Fin 2) : assocD witnessQBin n m = 1 := by
  fin_cases n <;> fin_cases m <;> rfl
private lemma witnessQBin_feasible : IsFeasibleAssociation witnessNet witnessQBin := by
  have hx := witnessQBin_x; have hd := witnessQBin_d
  have h1 (n : Fin 2) : assocFl witnessQBin n = 1 ∧ assocFs witnessQBin n = 1 ∧
      assocP witnessQBin n = 1 ∧ assocDPrime witnessQBin n = 1 / 2 := by
    fin_cases n <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [isFeasibleAssociation_iff]
  refine ⟨fun n ↦ by simp [hx], fun n ↦ by rw [(h1 n).1]; fin_cases n <;> norm_num [witnessNet],
    by simp [hx, fun n ↦ (h1 n).2.1]; norm_num [witnessNet],
    fun n ↦ by rw [(h1 n).2.2.1]; fin_cases n <;> norm_num [witnessNet],
    fun n ↦ by rw [(h1 n).2.2.2, hd n 0]; norm_num,
    fun n m ↦ by rw [hd n m]; fin_cases n <;> norm_num [witnessNet],
    fun n ↦ by rw [(h1 n).2.1]; norm_num,
    fun n m ↦ by rw [hx]; split_ifs <;> norm_num, fun m ↦ by simp [hx]⟩
private lemma witness_printed_lt :
    assocSurrogatePrinted witnessNet witnessAux witnessSh witnessQBin 0 <
      assocCoupledObj witnessNet witnessQBin 0 := by
  have hB0 : (1 / Real.log 2) * Real.log 2 = 1 :=
    div_mul_cancel₀ 1 (Real.log_pos (by norm_num)).ne'
  have hMbs0 : wiredMbsConst witnessNet 0 = 34 := by rw [wiredMbsConst_apply]; norm_num [witnessNet]
  have hloc0 : localCycleCost witnessNet witnessQBin 0 = 2 := by
    change 1 / (1 : ℝ) + 1 * 1 * 1 ^ 2 = 2; norm_num
  have hsbs0 : sbsCycleCost witnessNet witnessQBin 0 = 2 := by
    change 1 / (1 : ℝ) + 1 * 1 * 1 ^ 2 = 2; norm_num
  have hwire0 (m : Fin 2) : userWirelessCost witnessNet witnessQBin 0 m = 2 := by
    change wirelessFactor 1 1 (1 / Real.log 2) 1 1 1 = 2
    rw [wirelessFactor_apply, show (1 : ℝ) + 1 * 1 / 1 = 2 by norm_num, hB0]; norm_num
  have hp : assocX witnessQBin 0 0 = 1 ∧ assocX witnessQBin 0 1 = 0 ∧
      assocX witnessQBin 1 0 = 0 ∧ assocX witnessQBin 1 1 = 1 ∧ assocP witnessQBin 0 = 1 ∧
      assocD witnessQBin 0 0 = 1 ∧ assocD witnessQBin 0 1 = 1 ∧
      assocDPrime witnessQBin 0 = 1 / 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [assocSurrogatePrinted_apply, assocCoupledObj_apply, assocTermO_apply,
    assocTermS_apply, assocTermU_apply, assocTermV_apply, assocHatO_apply, assocHatS_apply,
    assocHatU_apply, updatedSurrogate_apply, hMbs0, hloc0, hsbs0, hwire0, Fin.sum_univ_two,
    Fin.isValue]
  rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2]
  dsimp only [witnessNet, witnessAux, witnessSh]
  simp only [Fin.isValue, Matrix.cons_val_zero, ite_true, ite_false, zero_ne_one]
  rw [show (1 : ℝ) + 1 * 1 / 1 = 2 by norm_num, hB0]; norm_num
private lemma witnessAux_eq :
    (∀ n m, witnessAux.beta n m =
        (witnessNet.d n - assocD witnessQBin n m) / (2 * localCycleCost witnessNet witnessQBin n) ∧
      witnessAux.alpha n m = assocX witnessQBin n m * witnessNet.c n /
        (2 * assocHatO witnessNet witnessQBin n m (witnessAux.beta n m) (witnessSh.e n m)) ∧
      witnessAux.delta n m = assocD witnessQBin n m /
        (2 * userWirelessCost witnessNet witnessQBin n m) ∧
      witnessAux.gamma n m = assocX witnessQBin n m /
        (2 * assocHatS witnessNet witnessQBin n m (witnessAux.delta n m) (witnessSh.h n m))) ∧
    (∀ n, witnessAux.zeta n = (assocD witnessQBin n 0 - assocDPrime witnessQBin n) /
        (2 * sbsCycleCost witnessNet witnessQBin n) ∧
      witnessAux.eps n = assocX witnessQBin n 0 /
        (2 * assocHatU witnessNet witnessQBin n (witnessAux.zeta n) (witnessSh.l n)) ∧
      witnessAux.eta n = assocX witnessQBin n 0 / (2 * assocDPrime witnessQBin n) ∧
      witnessAux.theta n = assocX witnessQBin n 1 / (2 * assocD witnessQBin n 1)) := by
  have hB : (1 / Real.log 2) * Real.log 2 = 1 :=
    div_mul_cancel₀ 1 (Real.log_pos (by norm_num)).ne'
  have hloc (n : Fin 2) : localCycleCost witnessNet witnessQBin n = 2 := by
    fin_cases n <;> { change 1 / (1 : ℝ) + 1 * 1 * 1 ^ 2 = 2; norm_num }
  have hsbs (n : Fin 2) : sbsCycleCost witnessNet witnessQBin n = 2 := by
    fin_cases n <;> { change 1 / (1 : ℝ) + 1 * 1 * 1 ^ 2 = 2; norm_num }
  have hwire (n m : Fin 2) : userWirelessCost witnessNet witnessQBin n m = 2 := by
    fin_cases n <;> fin_cases m <;>
      { change wirelessFactor 1 1 (1 / Real.log 2) 1 1 1 = 2
        rw [wirelessFactor_apply, show (1 : ℝ) + 1 * 1 / 1 = 2 by norm_num, hB]; norm_num }
  have hdP (n : Fin 2) : assocDPrime witnessQBin n = 1 / 2 := by fin_cases n <;> rfl
  refine ⟨fun n m ↦ ?_, fun n ↦ ?_⟩
  · simp only [assocHatO_apply, assocHatS_apply, updatedSurrogate_apply, hloc, hwire,
      witnessQBin_x, witnessQBin_d]
    fin_cases n <;> fin_cases m <;>
      dsimp only [witnessNet, witnessAux, witnessSh] <;> norm_num
  · simp only [assocHatU_apply, updatedSurrogate_apply, hsbs, witnessQBin_x, witnessQBin_d, hdP]
    fin_cases n <;> dsimp only [witnessAux, witnessSh] <;> norm_num
/-- Counterexample showing the printed Appendix D surrogate (`\label{th5}`, lines 1368–1397) can
strictly under-approximate `assocCoupledObj` on a feasible network allocation satisfying all
standing parameter-positivity assumptions and the printed Appendix D auxiliary formulas. -/
theorem exists_assocSurrogatePrinted_lt_assocCoupledObj :
    ∃ (net : HeterogeneousEdgeNetwork 2) (q : AssociationAllocation 2)
      (aux : AssocAux 2) (sh : AssocShift 2),
      IsFeasibleAssociation net q ∧
      (∀ n, 0 < net.d n) ∧ (∀ n, 1 < net.c n) ∧
      (∀ n, 0 < net.fMax n) ∧ (∀ n, 0 < net.pMax n) ∧
      (∀ n m, 0 < net.H n m) ∧ (∀ m, 0 < net.B m) ∧
      0 < net.sigmaSq ∧ 0 < net.r0 ∧ 0 < net.f0 ∧ 0 < net.Pbar ∧
      0 < net.kLocal ∧ 0 < net.kSbs ∧ 0 < net.kMbs ∧ 0 < net.fSbsMax ∧
      0 < net.w1 ∧ 0 < net.w2 ∧
      (∀ n m, 0 < aux.alpha n m + sh.b n m ∧ 0 < aux.beta n m + sh.e n m ∧
        0 < aux.gamma n m + sh.g n m ∧ 0 < aux.delta n m + sh.h n m) ∧
      (∀ n, 0 < aux.eps n + sh.j n ∧ 0 < aux.zeta n + sh.l n ∧
        0 < aux.eta n + sh.q n ∧ 0 < aux.theta n + sh.z n) ∧
      (∀ n m, 0 ≤ aux.alpha n m ∧ 0 ≤ sh.b n m ∧ 0 ≤ aux.beta n m ∧ 0 ≤ sh.e n m ∧
        0 ≤ aux.gamma n m ∧ 0 ≤ sh.g n m ∧ 0 ≤ aux.delta n m ∧ 0 ≤ sh.h n m) ∧
      (∀ n, 0 ≤ aux.eps n ∧ 0 ≤ sh.j n ∧ 0 ≤ aux.zeta n ∧ 0 ≤ sh.l n ∧
        0 ≤ aux.eta n ∧ 0 ≤ sh.q n ∧ 0 ≤ aux.theta n ∧ 0 ≤ sh.z n) ∧
      (∀ n m, aux.beta n m = (net.d n - assocD q n m) / (2 * localCycleCost net q n) ∧
        aux.alpha n m = assocX q n m * net.c n /
          (2 * assocHatO net q n m (aux.beta n m) (sh.e n m)) ∧
        aux.delta n m = assocD q n m / (2 * userWirelessCost net q n m) ∧
        aux.gamma n m = assocX q n m /
          (2 * assocHatS net q n m (aux.delta n m) (sh.h n m))) ∧
      (∀ n, aux.zeta n = (assocD q n 0 - assocDPrime q n) / (2 * sbsCycleCost net q n) ∧
        aux.eps n = assocX q n 0 / (2 * assocHatU net q n (aux.zeta n) (sh.l n)) ∧
        aux.eta n = assocX q n 0 / (2 * assocDPrime q n) ∧
        aux.theta n = assocX q n 1 / (2 * assocD q n 1)) ∧
      assocSurrogatePrinted net aux sh q 0 < assocCoupledObj net q 0 :=
  ⟨witnessNet, witnessQBin, witnessAux, witnessSh, witnessQBin_feasible,
    witnessNet_allPos.1, witnessNet_pos.2.2.1, witnessNet_allPos.2.1, witnessNet_allPos.2.2.1,
    witnessNet_pos.2.2.2.2, witnessNet_pos.2.2.2.1, witnessNet_allPos.2.2.2.1,
    witnessNet_allPos.2.2.2.2.1, witnessNet_allPos.2.2.2.2.2.1,
    witnessNet_allPos.2.2.2.2.2.2.1, witnessNet_allPos.2.2.2.2.2.2.2.1,
    witnessNet_allPos.2.2.2.2.2.2.2.2.1, witnessNet_allPos.2.2.2.2.2.2.2.2.2.1,
    witnessNet_allPos.2.2.2.2.2.2.2.2.2.2, witnessNet_pos.1, witnessNet_pos.2.1,
    fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [witnessAux, witnessSh],
    fun n ↦ by fin_cases n <;> norm_num [witnessAux, witnessSh],
    fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [witnessAux, witnessSh],
    fun n ↦ by fin_cases n <;> norm_num [witnessAux, witnessSh],
    witnessAux_eq.1, witnessAux_eq.2, witness_printed_lt⟩
end SurrogateComponentsAndPrinted

section ExactSurrogateAndRecovery
variable {N : ℕ} (net : HeterogeneousEdgeNetwork N)
/-- Joint convexity of the repaired exact surrogate `assocSurrogateExact` on
`assocConvexDomain net`. -/
theorem convexOn_assocSurrogateExact (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ)
    (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (n : Fin N)
    (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) (hkS : 0 ≤ net.kSbs)
    (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar) (hr0 : 0 < net.r0) (hf0 : 0 < net.f0)
    (hc : 0 ≤ net.c n) (hB : ∀ m, 0 < net.B m) (hH : ∀ m, 0 < net.H n m)
    (hsigma : 0 < net.sigmaSq)
    (hab : ∀ m, 0 < aux.alpha n m + sh.b n m) (hbe : ∀ m, 0 < aux.beta n m + sh.e n m)
    (hgg : ∀ m, 0 < aux.gamma n m + sh.g n m) (hdh : ∀ m, 0 < aux.delta n m + sh.h n m)
    (hkb : ∀ m, 0 < kappa n m + bX n m) (hej : 0 < aux.eps n + sh.j n)
    (hzl : 0 < aux.zeta n + sh.l n) (heq : 0 < aux.eta n + sh.q n)
    (htz : 0 < aux.theta n + sh.z n) :
    ConvexOn ℝ (assocConvexDomain net) (fun q ↦ assocSurrogateExact net aux kappa sh bX q n) := by
  have hX := convex_assocConvexDomain net
  have hO := (convexOn_finset_sum Finset.univ hX fun m _ ↦ convexOn_updatedSurrogate_x
    (convexOn_assocHatO net hw1 hw2 hkL n m (hbe m))
    (fun q _ ↦ assocHatO_apply net q n m _ _ ▸ updatedSurrogate_nonneg _ _ _ (hbe m))
    (convexOn_assocX_proj net n m) (fun q hq ↦ assocX_nonneg net q hq n m) (hab m)).smul hc
  have hS := convexOn_finset_sum Finset.univ hX fun m _ ↦ convexOn_updatedSurrogate_x
    (convexOn_assocHatS net hw1 hw2 n m (hB m) (hH m) hsigma (hdh m))
    (fun q _ ↦ assocHatS_apply net q n m _ _ ▸ updatedSurrogate_nonneg _ _ _ (hdh m))
    (convexOn_assocHatX net n m (hkb m))
    (fun q _ ↦ assocHatX_apply q n m _ _ ▸ updatedSurrogate_nonneg _ _ _ (hkb m)) (hgg m)
  have hU := (convexOn_updatedSurrogate_x (convexOn_assocHatU net hw1 hw2 hkS n hzl)
    (fun q _ ↦ assocHatU_apply net q n _ _ ▸ updatedSurrogate_nonneg _ _ _ hzl)
    (convexOn_assocX_proj net n 0) (fun q hq ↦ assocX_nonneg net q hq n 0) hej).smul hc
  have hC := wiredMbsConst_nonneg_at net hw1 hw2 hkM hPbar hr0 hf0 hc
  exact (((hO.add hS).add hU).add (convexOn_assocTerms_V net aux sh n hC.1 hC.2 heq htz)).congr
    fun q _ ↦ by
      simp only [Pi.add_apply, smul_eq_mul, Finset.mul_sum, assocSurrogateExact_apply]; ring
/-- Global majorization `assocCoupledObj ≤ assocSurrogateExact` on `assocConvexDomain net`. -/
theorem assocCoupledObj_le_assocSurrogateExact (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ)
    (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) {q : AssociationAllocation N}
    (hq : q ∈ assocConvexDomain net) (n : Fin N)
    (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar)
    (hr0 : 0 < net.r0) (hf0 : 0 < net.f0) (hc : 0 ≤ net.c n)
    (hab : ∀ m, 0 < aux.alpha n m + sh.b n m) (hbe : ∀ m, 0 < aux.beta n m + sh.e n m)
    (hgg : ∀ m, 0 < aux.gamma n m + sh.g n m) (hdh : ∀ m, 0 < aux.delta n m + sh.h n m)
    (hkb : ∀ m, 0 < kappa n m + bX n m) (hej : 0 < aux.eps n + sh.j n)
    (hzl : 0 < aux.zeta n + sh.l n) (heq : 0 < aux.eta n + sh.q n)
    (htz : 0 < aux.theta n + sh.z n) :
    assocCoupledObj net q n ≤ assocSurrogateExact net aux kappa sh bX q n := by
  have hO : assocTermO net q n ≤ ∑ m, net.c n * updatedSurrogate
      (fun q' ↦ assocHatO net q' n m (aux.beta n m) (sh.e n m)) (assocX · n m) q
      (aux.alpha n m) (sh.b n m) := by
    rw [assocTermO_apply]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1 := mul_le_updatedSurrogate (localCycleCost net · n)
      (fun q' ↦ net.d n - assocD q' n m) q (hbe m)
    have h2 := mul_le_updatedSurrogate (assocHatO net · n m (aux.beta n m) (sh.e n m))
      (assocX · n m) q (hab m)
    rw [show assocX q n m * (net.d n - assocD q n m) * localCycleCost net q n * net.c n =
      net.c n * (localCycleCost net q n * (net.d n - assocD q n m) * assocX q n m) by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h1 (assocX_nonneg net q hq n m)).trans h2) hc
  have hS : assocTermS net q n ≤ ∑ m, updatedSurrogate
      (fun q' ↦ assocHatS net q' n m (aux.delta n m) (sh.h n m))
      (fun q' ↦ assocHatX q' n m (kappa n m) (bX n m)) q (aux.gamma n m) (sh.g n m) := by
    rw [assocTermS_apply]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1 := mul_le_updatedSurrogate (userWirelessCost net · n m) (assocD · n m) q (hdh m)
    have h2 := mul_le_updatedSurrogate (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) q (hkb m)
    have h3 := mul_le_updatedSurrogate (assocHatS net · n m (aux.delta n m) (sh.h n m))
      (assocHatX · n m (kappa n m) (bX n m)) q (hgg m)
    have hsn : 0 ≤ ∑ j, assocX q j m := Finset.sum_nonneg fun j _ ↦ assocX_nonneg net q hq j m
    have hw : userWirelessCost net q n m = (net.w1 + net.w2 * assocP q n) /
        (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq)) :=
      wirelessFactor_apply _ _ _ _ _ _
    rw [show assocX q n m * (assocD q n m * (∑ j, assocX q j m) / (net.B m * Real.log
        (1 + assocP q n * net.H n m / net.sigmaSq))) * (net.w1 + net.w2 * assocP q n) =
        userWirelessCost net q n m * assocD q n m * ((∑ j, assocX q j m) * assocX q n m) by
      rw [hw]; ring]
    exact (mul_le_mul h1 h2 (mul_nonneg hsn (assocX_nonneg net q hq n m))
      (updatedSurrogate_nonneg _ _ _ (hdh m))).trans h3
  have hU : assocTermU net q n ≤ net.c n * updatedSurrogate
      (fun q' ↦ assocHatU net q' n (aux.zeta n) (sh.l n)) (assocX · n 0) q
      (aux.eps n) (sh.j n) := by
    rw [assocTermU_apply]
    have h1 := mul_le_updatedSurrogate (sbsCycleCost net · n)
      (fun q' ↦ assocD q' n 0 - assocDPrime q' n) q hzl
    have h2 := mul_le_updatedSurrogate (assocHatU net · n (aux.zeta n) (sh.l n))
      (assocX · n 0) q hej
    rw [show assocX q n 0 * (assocD q n 0 - assocDPrime q n) * sbsCycleCost net q n *
      net.c n = net.c n * (sbsCycleCost net q n * (assocD q n 0 - assocDPrime q n) *
      assocX q n 0) by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h1 (assocX_nonneg net q hq n 0)).trans h2) hc
  have hC := wiredMbsConst_nonneg_at net hw1 hw2 hkM hPbar hr0 hf0 hc
  have h1 := mul_le_updatedSurrogate (assocDPrime · n) (assocX · n 0) q heq
  have h2 := mul_le_updatedSurrogate (assocD · n 1) (assocX · n 1) q htz
  rw [assocCoupledObj_apply, assocSurrogateExact_apply, assocTermV_apply]
  linarith [mul_le_mul_of_nonneg_right h1 hC.2, mul_le_mul_of_nonneg_right h2 hC.1]

/-- Optimal positive-locus auxiliary vector `exactOptimalAux net q` for `assocSurrogateExact`. -/
noncomputable def exactOptimalAux (q : AssociationAllocation N) : AssocAux N where
  alpha n m := assocX q n m /
    (2 * assocHatO net q n m ((net.d n - assocD q n m) / (2 * localCycleCost net q n)) 0)
  beta n m := (net.d n - assocD q n m) / (2 * localCycleCost net q n)
  gamma n m := assocHatX q n m (assocX q n m / (2 * ∑ j, assocX q j m)) 0 /
    (2 * assocHatS net q n m (assocD q n m / (2 * userWirelessCost net q n m)) 0)
  delta n m := assocD q n m / (2 * userWirelessCost net q n m)
  eps n := assocX q n 0 /
    (2 * assocHatU net q n ((assocD q n 0 - assocDPrime q n) / (2 * sbsCycleCost net q n)) 0)
  zeta n := (assocD q n 0 - assocDPrime q n) / (2 * sbsCycleCost net q n)
  eta n := assocX q n 0 / (2 * assocDPrime q n)
  theta n := assocX q n 1 / (2 * assocD q n 1)
theorem exactOptimalAux_def (q : AssociationAllocation N) : exactOptimalAux net q =
    ⟨fun n m ↦ assocX q n m / (2 * assocHatO net q n m ((net.d n - assocD q n m) /
      (2 * localCycleCost net q n)) 0),
     fun n m ↦ (net.d n - assocD q n m) / (2 * localCycleCost net q n),
     fun n m ↦ assocHatX q n m (assocX q n m / (2 * ∑ j, assocX q j m)) 0 /
      (2 * assocHatS net q n m (assocD q n m / (2 * userWirelessCost net q n m)) 0),
     fun n m ↦ assocD q n m / (2 * userWirelessCost net q n m),
     fun n ↦ assocX q n 0 / (2 * assocHatU net q n ((assocD q n 0 - assocDPrime q n) /
      (2 * sbsCycleCost net q n)) 0),
     fun n ↦ (assocD q n 0 - assocDPrime q n) / (2 * sbsCycleCost net q n),
     fun n ↦ assocX q n 0 / (2 * assocDPrime q n),
     fun n ↦ assocX q n 1 / (2 * assocD q n 1)⟩ := by rfl
@[simp, grind =] theorem exactOptimalAux_alpha (q n m) : (exactOptimalAux net q).alpha n m =
    assocX q n m / (2 * assocHatO net q n m ((net.d n - assocD q n m) /
      (2 * localCycleCost net q n)) 0) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_beta (q n m) : (exactOptimalAux net q).beta n m =
    (net.d n - assocD q n m) / (2 * localCycleCost net q n) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_gamma (q n m) : (exactOptimalAux net q).gamma n m =
    assocHatX q n m (assocX q n m / (2 * ∑ j, assocX q j m)) 0 / (2 * assocHatS net q n m
      (assocD q n m / (2 * userWirelessCost net q n m)) 0) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_delta (q n m) : (exactOptimalAux net q).delta n m =
    assocD q n m / (2 * userWirelessCost net q n m) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_eps (q n) : (exactOptimalAux net q).eps n =
    assocX q n 0 / (2 * assocHatU net q n ((assocD q n 0 - assocDPrime q n) /
      (2 * sbsCycleCost net q n)) 0) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_zeta (q n) : (exactOptimalAux net q).zeta n =
    (assocD q n 0 - assocDPrime q n) / (2 * sbsCycleCost net q n) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_eta (q n) : (exactOptimalAux net q).eta n =
    assocX q n 0 / (2 * assocDPrime q n) := by rw [exactOptimalAux_def]
@[simp, grind =] theorem exactOptimalAux_theta (q n) : (exactOptimalAux net q).theta n =
    assocX q n 1 / (2 * assocD q n 1) := by rw [exactOptimalAux_def]
/-- Optimal positive-locus auxiliary variable `κ_{n,m}` decoupling `x_{n,m} (∑_j x_{j,m})`. -/
noncomputable def exactOptimalKappa (q : AssociationAllocation N) (n : Fin N) (m : Fin 2) : ℝ :=
  assocX q n m / (2 * ∑ j, assocX q j m)
theorem exactOptimalKappa_def :
    exactOptimalKappa (N := N) = fun q n m ↦ assocX q n m / (2 * ∑ j, assocX q j m) := by rfl
@[simp, grind =] theorem exactOptimalKappa_apply (q : AssociationAllocation N) (n m) :
    exactOptimalKappa q n m = assocX q n m / (2 * ∑ j, assocX q j m) := by
  rw [exactOptimalKappa_def]

private lemma updatedSurrogate_at_ratio {E : Type*} (A B : E → ℝ) (q : E)
    (hA : 0 < A q) (hB : 0 < B q) : updatedSurrogate A B q (B q / (2 * A q)) 0 = A q * B q :=
  (updatedSurrogate_eq_mul_iff hA (by rw [add_zero]; positivity)).mpr (by rw [sub_zero])
private lemma updatedSurrogate_two_stage_at_ratio {E : Type*} (A B C : E → ℝ) (q : E)
    (hA : 0 < A q) (hB : 0 < B q) (hC : 0 < C q) :
    let y1 := B q / (2 * A q)
    updatedSurrogate (fun q' ↦ updatedSurrogate A B q' y1 0) C q
      (C q / (2 * updatedSurrogate A B q y1 0)) 0 = A q * B q * C q := by
  intro y1; have h1 := updatedSurrogate_at_ratio A B q hA hB
  rw [updatedSurrogate_at_ratio (fun q' ↦ updatedSurrogate A B q' y1 0) C q
    (h1.symm ▸ mul_pos hA hB) hC, h1]
/-- Exact value recovery `assocSurrogateExact = assocCoupledObj` on the strictly positive
interior locus at `exactOptimalAux net q`, `exactOptimalKappa q`, and zero shifts. -/
theorem assocSurrogateExact_eq_assocCoupledObj_of_pos {q : AssociationAllocation N} (n : Fin N)
    (hx : ∀ j m, 0 < assocX q j m) (hfl : 0 < assocFl q n) (hfs : 0 < assocFs q n)
    (hP : 0 < assocP q n) (hd0 : ∀ m, 0 < assocD q n m) (hd1 : ∀ m, assocD q n m < net.d n)
    (hdP0 : 0 < assocDPrime q n) (hdP1 : assocDPrime q n < assocD q n 0)
    (hw1 : 0 < net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) (hkS : 0 ≤ net.kSbs)
    (hB : ∀ m, 0 < net.B m) (hH : ∀ m, 0 < net.H n m) (hsigma : 0 < net.sigmaSq) :
    assocSurrogateExact net (exactOptimalAux net q) (exactOptimalKappa q) zeroAssocShift 0 q n =
      assocCoupledObj net q n := by
  have : Nonempty (Fin N) := ⟨n⟩
  have hloc := localCycleCost_pos net hw1 hw2 hkL hfl
  have hsbs := sbsCycleCost_pos net hw1 hw2 hkS hfs
  have hwire (m) := userWirelessCost_pos net hw1 hw2 (hB m) (hH m) hsigma hP
  have hO (m : Fin 2) : net.c n * updatedSurrogate
      (fun q' ↦ assocHatO net q' n m ((exactOptimalAux net q).beta n m) 0) (assocX · n m) q
      ((exactOptimalAux net q).alpha n m) 0 =
      assocX q n m * (net.d n - assocD q n m) * localCycleCost net q n * net.c n := by
    have h := updatedSurrogate_two_stage_at_ratio (localCycleCost net · n)
      (fun q' ↦ net.d n - assocD q' n m) (assocX · n m) q hloc (sub_pos.mpr (hd1 m)) (hx n m)
    rw [exactOptimalAux_alpha, exactOptimalAux_beta]; simp only [assocHatO_apply] at h ⊢
    rw [h]; ring
  have hS (m : Fin 2) : updatedSurrogate
      (fun q' ↦ assocHatS net q' n m ((exactOptimalAux net q).delta n m) 0)
      (assocHatX · n m (exactOptimalKappa q n m) 0) q ((exactOptimalAux net q).gamma n m) 0 =
      assocX q n m * (assocD q n m * (∑ j, assocX q j m) /
        (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq))) *
        (net.w1 + net.w2 * assocP q n) := by
    have h1 : assocHatS net q n m ((exactOptimalAux net q).delta n m) 0 =
        userWirelessCost net q n m * assocD q n m :=
      exactOptimalAux_delta net q n m ▸ assocHatS_apply net q n m _ 0 ▸
        updatedSurrogate_at_ratio _ _ q (hwire m) (hd0 m)
    have hsum : 0 < ∑ j, assocX q j m := Finset.sum_pos (fun j _ ↦ hx j m) Finset.univ_nonempty
    have h2 : assocHatX q n m (exactOptimalKappa q n m) 0 = (∑ j, assocX q j m) * assocX q n m :=
      exactOptimalKappa_apply q n m ▸ assocHatX_apply q n m _ 0 ▸
        updatedSurrogate_at_ratio _ _ q hsum (hx n m)
    have h3 := updatedSurrogate_at_ratio
      (assocHatS net · n m ((exactOptimalAux net q).delta n m) 0)
      (assocHatX · n m (exactOptimalKappa q n m) 0) q
      (h1.symm ▸ mul_pos (hwire m) (hd0 m)) (h2.symm ▸ mul_pos hsum (hx n m))
    have hgam : (exactOptimalAux net q).gamma n m = assocHatX q n m (exactOptimalKappa q n m) 0 /
        (2 * assocHatS net q n m ((exactOptimalAux net q).delta n m) 0) := by
      rw [exactOptimalAux_gamma, exactOptimalAux_delta, exactOptimalKappa_apply]
    have hw : userWirelessCost net q n m = (net.w1 + net.w2 * assocP q n) /
        (net.B m * Real.log (1 + assocP q n * net.H n m / net.sigmaSq)) :=
      wirelessFactor_apply _ _ _ _ _ _
    rw [hgam, h3, h1, h2, hw]; ring
  have hU : net.c n * updatedSurrogate
      (fun q' ↦ assocHatU net q' n ((exactOptimalAux net q).zeta n) 0) (assocX · n 0) q
      ((exactOptimalAux net q).eps n) 0 = assocTermU net q n := by
    have h := updatedSurrogate_two_stage_at_ratio (sbsCycleCost net · n)
      (fun q' ↦ assocD q' n 0 - assocDPrime q' n) (assocX · n 0) q hsbs
      (sub_pos.mpr hdP1) (hx n 0)
    rw [exactOptimalAux_eps, exactOptimalAux_zeta, assocTermU_apply]
    simp only [assocHatU_apply] at h ⊢; rw [h]; ring
  rw [assocSurrogateExact_apply, assocCoupledObj_apply, assocTermO_apply, assocTermS_apply,
    assocTermV_apply]
  simp only [zeroAssocShift_b, zeroAssocShift_e, zeroAssocShift_g, zeroAssocShift_h,
    zeroAssocShift_j, zeroAssocShift_l, zeroAssocShift_q, zeroAssocShift_z, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun m _ ↦ hO m, Finset.sum_congr rfl fun m _ ↦ hS m, hU,
    exactOptimalAux_eta, exactOptimalAux_theta,
    updatedSurrogate_at_ratio (assocDPrime · n) (assocX · n 0) q hdP0 (hx n 0),
    updatedSurrogate_at_ratio (assocD · n 1) (assocX · n 1) q (hd0 1) (hx n 1)]; ring
end ExactSurrogateAndRecovery

section SbsConstraintSurrogate
variable {N : ℕ} (net : HeterogeneousEdgeNetwork N)
/-- Convexified SBS capacity constraint surrogate (`\label{userC3_1}`, line 1034). -/
noncomputable def sbsConstraintSurrogate (lam u : Fin N → ℝ) (q : AssociationAllocation N) : ℝ :=
  (∑ n, updatedSurrogate (assocFs · n) (assocX · n 0) q (lam n) (u n)) - net.fSbsMax
theorem sbsConstraintSurrogate_def : sbsConstraintSurrogate net = fun lam u q ↦
    (∑ n, updatedSurrogate (assocFs · n) (assocX · n 0) q (lam n) (u n)) - net.fSbsMax := by rfl
@[simp, grind =] theorem sbsConstraintSurrogate_apply (lam u q) : sbsConstraintSurrogate net lam
    u q = (∑ n, updatedSurrogate (assocFs · n) (assocX · n 0) q (lam n) (u n)) - net.fSbsMax := by
  rw [sbsConstraintSurrogate_def]
/-- Joint convexity of `sbsConstraintSurrogate` on `assocConvexDomain net`. -/
theorem convexOn_sbsConstraintSurrogate (lam u : Fin N → ℝ) (hlu : ∀ n, 0 < lam n + u n) :
    ConvexOn ℝ (assocConvexDomain net) (sbsConstraintSurrogate net lam u) := by
  have hX := convex_assocConvexDomain net
  have hS : ConvexOn ℝ (assocConvexDomain net)
      (fun q ↦ ∑ n, updatedSurrogate (assocFs · n) (assocX · n 0) q (lam n) (u n)) :=
    convexOn_finset_sum Finset.univ hX fun n _ ↦ convexOn_updatedSurrogate_x
      (convexOn_aff hX (assocFs · n) (fun q₁ q₂ a b ↦ assocFs_comb a b q₁ q₂ n))
      (fun q hq ↦ (assocFs_pos net hq n).le) (convexOn_assocX_proj net n 0)
      (fun q hq ↦ assocX_nonneg net q hq n 0) (hlu n)
  exact (hS.sub (concaveOn_const net.fSbsMax hX)).congr fun _ _ ↦ by
    simp only [Pi.sub_apply, sbsConstraintSurrogate_apply]
/-- Nonpositivity of `sbsConstraintSurrogate` guarantees original SBS capacity `(C_3)`. -/
theorem sbs_capacity_of_sbsConstraintSurrogate_nonpos {lam u : Fin N → ℝ}
    {q : AssociationAllocation N} (hlu : ∀ n, 0 < lam n + u n)
    (hs : sbsConstraintSurrogate net lam u q ≤ 0) :
    ∑ n, assocX q n 0 * assocFs q n ≤ net.fSbsMax := by
  have hle : ∑ n, assocX q n 0 * assocFs q n ≤
      ∑ n, updatedSurrogate (assocFs · n) (assocX · n 0) q (lam n) (u n) :=
    Finset.sum_le_sum fun n _ ↦ mul_comm _ (assocFs q n) ▸
      mul_le_updatedSurrogate (assocFs · n) (assocX · n 0) q (hlu n)
  rw [sbsConstraintSurrogate_apply] at hs; linarith
/-- Exact recovery of the SBS capacity constraint at `λ_n = x_{n,0} / (2 f_n^s)` and `u = 0`. -/
theorem sbsConstraintSurrogate_eq_of_pos (q : AssociationAllocation N)
    (hx : ∀ n, 0 < assocX q n 0) (hfs : ∀ n, 0 < assocFs q n) :
    sbsConstraintSurrogate net (fun n ↦ assocX q n 0 / (2 * assocFs q n)) 0 q =
      (∑ n, assocX q n 0 * assocFs q n) - net.fSbsMax := by
  rw [sbsConstraintSurrogate_apply]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Pi.zero_apply, updatedSurrogate_at_ratio (assocFs · n) (assocX · n 0) q (hfs n) (hx n),
    mul_comm]
end SbsConstraintSurrogate

section SubproblemAndAlgorithms
variable {N : ℕ} (net : HeterogeneousEdgeNetwork N)
/-- Convexified feasible set for subproblem (`\label{transformedproblem}`, lines 1041–1044). -/
def assocSubproblemFeasibleSet (lam u : Fin N → ℝ) : Set (AssociationAllocation N) :=
  {q ∈ assocConvexDomain net | sbsConstraintSurrogate net lam u q ≤ 0}
theorem assocSubproblemFeasibleSet_def (lam u : Fin N → ℝ) : assocSubproblemFeasibleSet net lam
    u = {q ∈ assocConvexDomain net | sbsConstraintSurrogate net lam u q ≤ 0} := by rfl
@[simp, grind =] theorem mem_assocSubproblemFeasibleSet_iff (lam u q) :
    q ∈ assocSubproblemFeasibleSet net lam u ↔
      q ∈ assocConvexDomain net ∧ sbsConstraintSurrogate net lam u q ≤ 0 := by
  rw [assocSubproblemFeasibleSet_def]; rfl
/-- Convexity of `assocSubproblemFeasibleSet` and soundness w.r.t. the SBS capacity budget. -/
theorem convex_assocSubproblemFeasibleSet (lam u : Fin N → ℝ) (hlu : ∀ n, 0 < lam n + u n) :
    Convex ℝ (assocSubproblemFeasibleSet net lam u) ∧ assocSubproblemFeasibleSet net lam u ⊆
      {q ∈ assocConvexDomain net | ∑ n, assocX q n 0 * assocFs q n ≤ net.fSbsMax} :=
  ⟨fun _ ⟨h₁, hs₁⟩ _ ⟨h₂, hs₂⟩ a b ha hb hab ↦ ⟨convex_assocConvexDomain net h₁ h₂ ha hb hab, by
    have hle := (convexOn_sbsConstraintSurrogate net lam u hlu).2 h₁ h₂ ha hb hab
    simp only [smul_eq_mul] at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos ha hs₁, mul_nonpos_of_nonneg_of_nonpos hb hs₂]⟩,
   fun _ ⟨hq, hs⟩ ↦ ⟨hq, sbs_capacity_of_sbsConstraintSurrogate_nonpos net hlu hs⟩⟩
/-- Subproblem objective `\sum_n \widetilde{Q}_n^{\mathrm{exact}} - τ H(x | x^{(i)})`
(`\label{transformedproblem}`, line 1042). -/
noncomputable def assocSubproblemObj (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ)
    (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ)
    (q : AssociationAllocation N) : ℝ :=
  (∑ n, assocSurrogateExact net aux kappa sh bX q n) - tau * scaLinearizedPenalty (assocX q) xPrev
theorem assocSubproblemObj_def : assocSubproblemObj net = fun aux kappa sh bX tau xPrev q ↦
    (∑ n, assocSurrogateExact net aux kappa sh bX q n) -
      tau * scaLinearizedPenalty (assocX q) xPrev := by rfl
@[simp, grind =] theorem assocSubproblemObj_apply (aux kappa sh bX tau xPrev q) :
    assocSubproblemObj net aux kappa sh bX tau xPrev q =
      (∑ n, assocSurrogateExact net aux kappa sh bX q n) -
        tau * scaLinearizedPenalty (assocX q) xPrev := by rw [assocSubproblemObj_def]
/-- Joint convexity of `assocSubproblemObj` on `assocConvexDomain net`. -/
theorem convexOn_assocSubproblemObj (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ)
    (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ)
    (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) (hkS : 0 ≤ net.kSbs)
    (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar) (hr0 : 0 < net.r0) (hf0 : 0 < net.f0)
    (hc : ∀ n, 0 ≤ net.c n) (hB : ∀ m, 0 < net.B m) (hH : ∀ n m, 0 < net.H n m)
    (hsigma : 0 < net.sigmaSq)
    (hab : ∀ n m, 0 < aux.alpha n m + sh.b n m) (hbe : ∀ n m, 0 < aux.beta n m + sh.e n m)
    (hgg : ∀ n m, 0 < aux.gamma n m + sh.g n m) (hdh : ∀ n m, 0 < aux.delta n m + sh.h n m)
    (hkb : ∀ n m, 0 < kappa n m + bX n m) (hej : ∀ n, 0 < aux.eps n + sh.j n)
    (hzl : ∀ n, 0 < aux.zeta n + sh.l n) (heq : ∀ n, 0 < aux.eta n + sh.q n)
    (htz : ∀ n, 0 < aux.theta n + sh.z n) :
    ConvexOn ℝ (assocConvexDomain net) (assocSubproblemObj net aux kappa sh bX tau xPrev) := by
  have hX := convex_assocConvexDomain net
  have hSum := convexOn_finset_sum Finset.univ hX fun n _ ↦ convexOn_assocSurrogateExact net aux
    kappa sh bX n hw1 hw2 hkL hkS hkM hPbar hr0 hf0 (hc n) hB (hH n) hsigma (hab n) (hbe n)
    (hgg n) (hdh n) (hkb n) (hej n) (hzl n) (heq n) (htz n)
  have hSca : ConvexOn ℝ (assocConvexDomain net)
      (fun q ↦ -tau * scaLinearizedPenalty (assocX q) xPrev) :=
    ⟨hX, fun q₁ _ q₂ _ a b ha hb hab' ↦ by
      have hc0 := (convexOn_neg_scaLinearizedPenalty convex_univ tau xPrev).2
        (mem_univ (assocX q₁)) (mem_univ (assocX q₂)) ha hb hab'
      have hlin : assocX (a • q₁ + b • q₂) = a • assocX q₁ + b • assocX q₂ := by
        ext n m; exact assocX_comb a b q₁ q₂ n m
      simpa only [hlin] using hc0⟩
  exact (hSum.add hSca).congr fun q _ ↦ by simp only [Pi.add_apply, assocSubproblemObj_apply]; ring
/-- Intra-subproblem sequence (`\label{intra}`, Algorithm 6) with exact surrogate updates
and fixed positive shifts/penalty linearization around `xPrev`. -/
def IsIntraAssocSeq (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (u : Fin N → ℝ)
    (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ) (qSeq : ℕ → AssociationAllocation N)
    (auxSeq : ℕ → AssocAux N) (kSeq : ℕ → Fin N → Fin 2 → ℝ) (lamSeq : ℕ → Fin N → ℝ) : Prop :=
  (∀ k, qSeq k ∈ assocSubproblemFeasibleSet net (lamSeq k) u ∧ IsMinOn (assocSubproblemObj net
    (auxSeq k) (kSeq k) sh bX tau xPrev) (assocSubproblemFeasibleSet net (lamSeq k) u)
    (qSeq (k + 1))) ∧
  (∀ k n m, (auxSeq k).beta n m = updatedAux (localCycleCost net · n)
      (fun q' ↦ net.d n - assocD q' n m) (sh.e n m) (qSeq k) ∧ (auxSeq k).alpha n m =
      updatedAux (assocHatO net · n m ((auxSeq k).beta n m) (sh.e n m)) (assocX · n m)
        (sh.b n m) (qSeq k) ∧ (auxSeq k).delta n m = updatedAux (userWirelessCost net · n m)
      (assocD · n m) (sh.h n m) (qSeq k) ∧ kSeq k n m =
      updatedAux (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) (bX n m) (qSeq k) ∧
      (auxSeq k).gamma n m = updatedAux (assocHatS net · n m ((auxSeq k).delta n m) (sh.h n m))
        (assocHatX · n m (kSeq k n m) (bX n m)) (sh.g n m) (qSeq k)) ∧
  (∀ k n, (auxSeq k).zeta n = updatedAux (sbsCycleCost net · n)
      (fun q' ↦ assocD q' n 0 - assocDPrime q' n) (sh.l n) (qSeq k) ∧ (auxSeq k).eps n =
      updatedAux (assocHatU net · n ((auxSeq k).zeta n) (sh.l n)) (assocX · n 0) (sh.j n)
        (qSeq k) ∧ (auxSeq k).eta n = updatedAux (assocDPrime · n) (assocX · n 0) (sh.q n)
      (qSeq k) ∧ (auxSeq k).theta n = updatedAux (assocD · n 1) (assocX · n 1) (sh.z n) (qSeq k) ∧
      lamSeq k n = updatedAux (assocFs · n) (assocX · n 0) (u n) (qSeq k))
theorem isIntraAssocSeq_def (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ) (u : Fin N → ℝ)
    (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ) (qSeq : ℕ → AssociationAllocation N)
    (auxSeq : ℕ → AssocAux N) (kSeq : ℕ → Fin N → Fin 2 → ℝ) (lamSeq : ℕ → Fin N → ℝ) :
    IsIntraAssocSeq net sh bX u tau xPrev qSeq auxSeq kSeq lamSeq = ((∀ k, qSeq k ∈
      assocSubproblemFeasibleSet net (lamSeq k) u ∧ IsMinOn (assocSubproblemObj net (auxSeq k)
        (kSeq k) sh bX tau xPrev) (assocSubproblemFeasibleSet net (lamSeq k) u) (qSeq (k + 1))) ∧
    (∀ k n m, (auxSeq k).beta n m = updatedAux (localCycleCost net · n)
        (fun q' ↦ net.d n - assocD q' n m) (sh.e n m) (qSeq k) ∧ (auxSeq k).alpha n m =
        updatedAux (assocHatO net · n m ((auxSeq k).beta n m) (sh.e n m)) (assocX · n m)
          (sh.b n m) (qSeq k) ∧ (auxSeq k).delta n m = updatedAux (userWirelessCost net · n m)
        (assocD · n m) (sh.h n m) (qSeq k) ∧ kSeq k n m =
        updatedAux (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) (bX n m) (qSeq k) ∧
        (auxSeq k).gamma n m = updatedAux (assocHatS net · n m ((auxSeq k).delta n m) (sh.h n m))
          (assocHatX · n m (kSeq k n m) (bX n m)) (sh.g n m) (qSeq k)) ∧
    (∀ k n, (auxSeq k).zeta n = updatedAux (sbsCycleCost net · n)
        (fun q' ↦ assocD q' n 0 - assocDPrime q' n) (sh.l n) (qSeq k) ∧ (auxSeq k).eps n =
        updatedAux (assocHatU net · n ((auxSeq k).zeta n) (sh.l n)) (assocX · n 0) (sh.j n)
          (qSeq k) ∧ (auxSeq k).eta n = updatedAux (assocDPrime · n) (assocX · n 0) (sh.q n)
        (qSeq k) ∧ (auxSeq k).theta n = updatedAux (assocD · n 1) (assocX · n 1) (sh.z n)
        (qSeq k) ∧ lamSeq k n = updatedAux (assocFs · n) (assocX · n 0) (u n) (qSeq k))) := by rfl
@[simp, grind =] theorem isIntraAssocSeq_iff (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ)
    (u : Fin N → ℝ) (tau : ℝ) (xPrev : Fin N → Fin 2 → ℝ) (qSeq : ℕ → AssociationAllocation N)
    (auxSeq : ℕ → AssocAux N) (kSeq : ℕ → Fin N → Fin 2 → ℝ) (lamSeq : ℕ → Fin N → ℝ) :
    IsIntraAssocSeq net sh bX u tau xPrev qSeq auxSeq kSeq lamSeq ↔ (∀ k, qSeq k ∈
      assocSubproblemFeasibleSet net (lamSeq k) u ∧ IsMinOn (assocSubproblemObj net (auxSeq k)
        (kSeq k) sh bX tau xPrev) (assocSubproblemFeasibleSet net (lamSeq k) u) (qSeq (k + 1))) ∧
    (∀ k n m, (auxSeq k).beta n m = updatedAux (localCycleCost net · n)
        (fun q' ↦ net.d n - assocD q' n m) (sh.e n m) (qSeq k) ∧ (auxSeq k).alpha n m =
        updatedAux (assocHatO net · n m ((auxSeq k).beta n m) (sh.e n m)) (assocX · n m)
          (sh.b n m) (qSeq k) ∧ (auxSeq k).delta n m = updatedAux (userWirelessCost net · n m)
        (assocD · n m) (sh.h n m) (qSeq k) ∧ kSeq k n m =
        updatedAux (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) (bX n m) (qSeq k) ∧
        (auxSeq k).gamma n m = updatedAux (assocHatS net · n m ((auxSeq k).delta n m) (sh.h n m))
          (assocHatX · n m (kSeq k n m) (bX n m)) (sh.g n m) (qSeq k)) ∧
    (∀ k n, (auxSeq k).zeta n = updatedAux (sbsCycleCost net · n)
        (fun q' ↦ assocD q' n 0 - assocDPrime q' n) (sh.l n) (qSeq k) ∧ (auxSeq k).eps n =
        updatedAux (assocHatU net · n ((auxSeq k).zeta n) (sh.l n)) (assocX · n 0) (sh.j n)
          (qSeq k) ∧ (auxSeq k).eta n = updatedAux (assocDPrime · n) (assocX · n 0) (sh.q n)
        (qSeq k) ∧ (auxSeq k).theta n = updatedAux (assocD · n 1) (assocX · n 1) (sh.z n)
        (qSeq k) ∧ lamSeq k n = updatedAux (assocFs · n) (assocX · n 0) (u n) (qSeq k)) := by
  rw [isIntraAssocSeq_def]

private lemma updatedSurrogate_chain_le {E : Type*} {A₁ A₂ B₁ B₂ : E → ℝ} {q : E}
    {y₁ y₀ c : ℝ} (hc : 0 < c) (hA1 : 0 < A₁ q) (hA : A₁ q ≤ A₂ q) (hB1 : 0 ≤ B₁ q)
    (hB : B₁ q ≤ B₂ q) (hy0 : 0 ≤ y₀) (hy1 : y₁ = updatedAux A₁ B₁ c q) :
    updatedSurrogate A₁ B₁ q y₁ c ≤ updatedSurrogate A₂ B₂ q y₀ c := by
  have hyc : 0 < y₀ + c := lt_of_lt_of_le hc (by linarith)
  refine (hy1 ▸ updatedSurrogate_updatedAux_le hA1 hB1 hy0 hyc).trans ?_
  simp only [updatedSurrogate_apply]
  exact add_le_add (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hA1.le (hA1.le.trans hA)).mpr hA)
    hyc.le) (div_le_div_of_nonneg_right ((sq_le_sq₀ hB1 (hB1.trans hB)).mpr hB) (by positivity))
private lemma updatedSurrogate_self_le {E : Type*} {A B : E → ℝ} {q : E} {y₁ y₀ c : ℝ}
    (hc : 0 < c) (hA : 0 < A q) (hB : 0 ≤ B q) (hy0 : 0 ≤ y₀) (hy1 : y₁ = updatedAux A B c q) :
    updatedSurrogate A B q y₁ c ≤ updatedSurrogate A B q y₀ c :=
  updatedSurrogate_chain_le hc hA le_rfl hB le_rfl hy0 hy1
private lemma updatedSurrogate_two_stage_le {E : Type*} {A B C : E → ℝ} {q : E}
    {y₁ y₀ y₂ y₂₀ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA : 0 < A q) (hB : 0 ≤ B q)
    (hC : 0 ≤ C q) (hy₀ : 0 ≤ y₀) (hy₂₀ : 0 ≤ y₂₀) (hy₁ : y₁ = updatedAux A B c₁ q)
    (hy₂ : y₂ = updatedAux (fun q' ↦ updatedSurrogate A B q' y₁ c₁) C c₂ q) :
    updatedSurrogate (fun q' ↦ updatedSurrogate A B q' y₁ c₁) C q y₂ c₂ ≤
      updatedSurrogate (fun q' ↦ updatedSurrogate A B q' y₀ c₁) C q y₂₀ c₂ := by
  have hy₁_nn : 0 ≤ y₁ := hy₁ ▸ updatedAux_nonneg A B c₁ q
  have hpos : 0 < updatedSurrogate A B q y₁ c₁ := by
    rw [updatedSurrogate_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hA) (by linarith)) (by positivity)
  exact updatedSurrogate_chain_le hc₂ hpos (updatedSurrogate_self_le hc₁ hA hB hy₀ hy₁)
    hC le_rfl hy₂₀ hy₂
private lemma updatedSurrogate_updatedAux_le_nonneg {E : Type*} (A B : E → ℝ) {q q₀ : E}
    {c : ℝ} (hc : 0 < c) (hA : 0 ≤ A q) (hB : 0 ≤ B q) (hzero : A q = 0 → B q = 0) :
    updatedSurrogate A B q (updatedAux A B c q) c ≤
      updatedSurrogate A B q (updatedAux A B c q₀) c := by
  rcases hA.eq_or_lt with hA0 | hApos
  · simp [updatedSurrogate_apply, ← hA0, hzero hA0.symm]
  · exact updatedSurrogate_updatedAux_le hApos hB (updatedAux_nonneg _ _ _ _)
      (lt_of_lt_of_le hc (by linarith [updatedAux_nonneg A B c q₀]))

/-- Monotone descent of `assocSubproblemObj` along any `IsIntraAssocSeq` sequence (Algorithm 6).
-/
theorem assocSubproblemObj_intraSeq_antitone {sh : AssocShift N} {bX : Fin N → Fin 2 → ℝ}
    {u : Fin N → ℝ} {tau : ℝ} {xPrev : Fin N → Fin 2 → ℝ} {qSeq : ℕ → AssociationAllocation N}
    {auxSeq : ℕ → AssocAux N} {kSeq : ℕ → Fin N → Fin 2 → ℝ} {lamSeq : ℕ → Fin N → ℝ}
    (hSeq : IsIntraAssocSeq net sh bX u tau xPrev qSeq auxSeq kSeq lamSeq)
    (hw1 : 0 < net.w1) (hw2 : 0 ≤ net.w2) (hkL : 0 ≤ net.kLocal) (hkS : 0 ≤ net.kSbs)
    (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar) (hr0 : 0 < net.r0) (hf0 : 0 < net.f0)
    (hc : ∀ n, 0 ≤ net.c n) (hB : ∀ m, 0 < net.B m) (hH : ∀ n m, 0 < net.H n m)
    (hsigma : 0 < net.sigmaSq)
    (hdP : ∀ k n, 0 < assocDPrime (qSeq k) n) (hd1 : ∀ k n, 0 < assocD (qSeq k) n 1)
    (hb : ∀ n m, 0 < sh.b n m) (he : ∀ n m, 0 < sh.e n m) (hg : ∀ n m, 0 < sh.g n m)
    (hh : ∀ n m, 0 < sh.h n m) (hbX : ∀ n m, 0 < bX n m)
    (hj : ∀ n, 0 < sh.j n) (hl : ∀ n, 0 < sh.l n) (hq : ∀ n, 0 < sh.q n)
    (hz : ∀ n, 0 < sh.z n) :
    Antitone (fun k ↦ assocSubproblemObj net (auxSeq k) (kSeq k) sh bX tau xPrev (qSeq k)) := by
  rcases (isIntraAssocSeq_iff net sh bX u tau xPrev qSeq auxSeq kSeq lamSeq).mp hSeq with
    ⟨hqDom, hupd2, hupd1⟩
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := (hqDom k).2 (hqDom k).1; dsimp only [Set.mem_ofPred_eq] at hstep
  suffices haux : ∀ n, assocSurrogateExact net (auxSeq (k + 1)) (kSeq (k + 1)) sh bX
      (qSeq (k + 1)) n ≤ assocSurrogateExact net (auxSeq k) (kSeq k) sh bX (qSeq (k + 1)) n by
    have hs := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ haux n
    change assocSubproblemObj net (auxSeq (k + 1)) (kSeq (k + 1)) sh bX tau xPrev (qSeq (k + 1)) ≤
      assocSubproblemObj net (auxSeq k) (kSeq k) sh bX tau xPrev (qSeq k)
    rw [assocSubproblemObj_apply] at hstep ⊢; linarith
  intro n; have hd := (hqDom (k + 1)).1.1
  have hloc := localCycleCost_pos net hw1 hw2 hkL (assocFl_pos net hd n)
  have hsbs := sbsCycleCost_pos net hw1 hw2 hkS (assocFs_pos net hd n)
  have hwire (m) := userWirelessCost_pos net hw1 hw2 (hB m) (hH n m) hsigma (assocP_pos net hd n)
  have hO := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
    (updatedSurrogate_two_stage_le (A := fun q' ↦ localCycleCost net q' n)
      (B := fun q' ↦ net.d n - assocD q' n m) (C := fun q' ↦ assocX q' n m)
      (q := qSeq (k + 1)) (y₀ := (auxSeq k).beta n m) (y₂₀ := (auxSeq k).alpha n m)
      (he n m) (hb n m) hloc (sub_nonneg.mpr (assocD_mem net hd n m).2)
      (assocX_nonneg net _ hd n m)
      (by rw [(hupd2 k n m).1]; exact updatedAux_nonneg _ _ _ _)
      (by rw [(hupd2 k n m).2.1]; exact updatedAux_nonneg _ _ _ _)
      (hupd2 (k + 1) n m).1 (hupd2 (k + 1) n m).2.1) (hc n)
  have hS := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ by
    rcases hupd2 (k + 1) n m with ⟨_, _, hdl1, hk1, hg1⟩
    rcases hupd2 k n m with ⟨_, _, hdl0, hk0, hg0⟩
    have hdh1 : 0 < (auxSeq (k + 1)).delta n m + sh.h n m :=
      lt_of_lt_of_le (hh n m) (le_add_of_nonneg_left (hdl1 ▸ updatedAux_nonneg _ _ _ _))
    have hkb1 : 0 < kSeq (k + 1) n m + bX n m :=
      lt_of_lt_of_le (hbX n m) (le_add_of_nonneg_left (hk1 ▸ updatedAux_nonneg _ _ _ _))
    have hhatS := updatedSurrogate_self_le (A := fun q' ↦ userWirelessCost net q' n m)
      (B := fun q' ↦ assocD q' n m) (q := qSeq (k + 1)) (y₀ := (auxSeq k).delta n m)
      (hh n m) (hwire m) (assocD_mem net hd n m).1
      (by rw [hdl0]; exact updatedAux_nonneg _ _ _ _) hdl1
    have hhatX : assocHatX (qSeq (k + 1)) n m (kSeq (k + 1) n m) (bX n m) ≤
        assocHatX (qSeq (k + 1)) n m (kSeq k n m) (bX n m) := by
      rw [hk1, hk0, assocHatX_apply, assocHatX_apply]
      exact updatedSurrogate_updatedAux_le_nonneg (fun q' ↦ ∑ j, assocX q' j m)
        (fun q' ↦ assocX q' n m) (hbX n m) (Finset.sum_nonneg fun j _ ↦ assocX_nonneg net _ hd j m)
        (assocX_nonneg net _ hd n m) fun h0 ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          assocX_nonneg net _ hd j m).mp h0 n (Finset.mem_univ n)
    have hpos : 0 < assocHatS net (qSeq (k + 1)) n m ((auxSeq (k + 1)).delta n m) (sh.h n m) := by
      rw [assocHatS_apply, updatedSurrogate_apply]
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (hwire m)) hdh1) (by positivity)
    have hB1 : 0 ≤ assocHatX (qSeq (k + 1)) n m (kSeq (k + 1) n m) (bX n m) := by
      rw [assocHatX_apply]
      exact updatedSurrogate_nonneg _ _ _ hkb1
    exact updatedSurrogate_chain_le
      (A₁ := fun q' ↦ assocHatS net q' n m ((auxSeq (k + 1)).delta n m) (sh.h n m))
      (A₂ := fun q' ↦ assocHatS net q' n m ((auxSeq k).delta n m) (sh.h n m))
      (B₁ := fun q' ↦ assocHatX q' n m (kSeq (k + 1) n m) (bX n m))
      (B₂ := fun q' ↦ assocHatX q' n m (kSeq k n m) (bX n m))
      (q := qSeq (k + 1)) (y₀ := (auxSeq k).gamma n m) (hg n m) hpos hhatS hB1 hhatX
      (by rw [hg0]; exact updatedAux_nonneg _ _ _ _) hg1
  have hU := mul_le_mul_of_nonneg_left
    (updatedSurrogate_two_stage_le (A := fun q' ↦ sbsCycleCost net q' n)
      (B := fun q' ↦ assocD q' n 0 - assocDPrime q' n) (C := fun q' ↦ assocX q' n 0)
      (q := qSeq (k + 1)) (y₀ := (auxSeq k).zeta n) (y₂₀ := (auxSeq k).eps n)
      (hl n) (hj n) hsbs (sub_nonneg.mpr (assocDPrime_mem net hd n).2)
      (assocX_nonneg net _ hd n 0)
      (by rw [(hupd1 k n).1]; exact updatedAux_nonneg _ _ _ _)
      (by rw [(hupd1 k n).2.1]; exact updatedAux_nonneg _ _ _ _)
      (hupd1 (k + 1) n).1 (hupd1 (k + 1) n).2.1) (hc n)
  have hV1 := updatedSurrogate_self_le (A := fun q' ↦ assocDPrime q' n)
    (B := fun q' ↦ assocX q' n 0) (q := qSeq (k + 1)) (y₀ := (auxSeq k).eta n)
    (hq n) (hdP (k + 1) n) (assocX_nonneg net _ hd n 0)
    (by rw [(hupd1 k n).2.2.1]; exact updatedAux_nonneg _ _ _ _) (hupd1 (k + 1) n).2.2.1
  have hV2 := updatedSurrogate_self_le (A := fun q' ↦ assocD q' n 1)
    (B := fun q' ↦ assocX q' n 1) (q := qSeq (k + 1)) (y₀ := (auxSeq k).theta n)
    (hz n) (hd1 (k + 1) n) (assocX_nonneg net _ hd n 1)
    (by rw [(hupd1 k n).2.2.2.1]; exact updatedAux_nonneg _ _ _ _) (hupd1 (k + 1) n).2.2.2.1
  have hC := wiredMbsConst_nonneg_at net hw1.le hw2 hkM hPbar hr0 hf0 (hc n)
  rw [assocSurrogateExact_apply, assocSurrogateExact_apply]
  exact add_le_add (add_le_add (add_le_add (add_le_add hO hS) hU)
    (mul_le_mul_of_nonneg_right hV1 hC.2)) (mul_le_mul_of_nonneg_right hV2 hC.1)

/-- Penalized original coupled objective `∑ n, Q_n(q) - τ ∑_{n,m} x_{n,m} (x_{n,m} - 1)`
(`\label{ofSCA}`, line 986). -/
noncomputable def penalizedCoupledObj (tau : ℝ) (q : AssociationAllocation N) : ℝ :=
  (∑ n, assocCoupledObj net q n) - tau * scaPenaltyTerm (assocX q)
theorem penalizedCoupledObj_def : penalizedCoupledObj net = fun tau q ↦
    (∑ n, assocCoupledObj net q n) - tau * scaPenaltyTerm (assocX q) := by rfl
@[simp, grind =] theorem penalizedCoupledObj_apply (tau q) : penalizedCoupledObj net tau q =
    (∑ n, assocCoupledObj net q n) - tau * scaPenaltyTerm (assocX q) := by
  rw [penalizedCoupledObj_def]
/-- Inter-subproblem SCA sequence (`\label{inter}`, Algorithm 5), where each iterate solves the
relaxed subproblem and achieves zero surrogate gap against `assocCoupledObj`. -/
def IsInterAssocSeq (tau : ℝ) (qSeq : ℕ → AssociationAllocation N) : Prop :=
  (∀ i, qSeq i ∈ assocConvexDomain net ∧ ∑ n, assocX (qSeq i) n 0 * assocFs (qSeq i) n ≤
    net.fSbsMax) ∧ (∀ i, ∃ (aux : AssocAux N) (kappa : Fin N → Fin 2 → ℝ) (sh : AssocShift N)
    (bX : Fin N → Fin 2 → ℝ), (∀ n m, 0 < aux.alpha n m + sh.b n m ∧
      0 < aux.beta n m + sh.e n m ∧ 0 < aux.gamma n m + sh.g n m ∧ 0 < aux.delta n m + sh.h n m ∧
      0 < kappa n m + bX n m) ∧ (∀ n, 0 < aux.eps n + sh.j n ∧ 0 < aux.zeta n + sh.l n ∧
      0 < aux.eta n + sh.q n ∧ 0 < aux.theta n + sh.z n) ∧ assocSubproblemObj net aux kappa sh bX
      tau (assocX (qSeq i)) (qSeq (i + 1)) ≤ assocSubproblemObj net aux kappa sh bX tau
      (assocX (qSeq i)) (qSeq i) ∧ (∑ n, assocSurrogateExact net aux kappa sh bX (qSeq i) n) =
      ∑ n, assocCoupledObj net (qSeq i) n)
theorem isInterAssocSeq_def (tau : ℝ) (qSeq : ℕ → AssociationAllocation N) :
    IsInterAssocSeq net tau qSeq = ((∀ i, qSeq i ∈ assocConvexDomain net ∧
      ∑ n, assocX (qSeq i) n 0 * assocFs (qSeq i) n ≤ net.fSbsMax) ∧ (∀ i, ∃ (aux : AssocAux N)
      (kappa : Fin N → Fin 2 → ℝ) (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ), (∀ n m,
        0 < aux.alpha n m + sh.b n m ∧ 0 < aux.beta n m + sh.e n m ∧
        0 < aux.gamma n m + sh.g n m ∧ 0 < aux.delta n m + sh.h n m ∧ 0 < kappa n m + bX n m) ∧
      (∀ n, 0 < aux.eps n + sh.j n ∧ 0 < aux.zeta n + sh.l n ∧ 0 < aux.eta n + sh.q n ∧
        0 < aux.theta n + sh.z n) ∧ assocSubproblemObj net aux kappa sh bX tau (assocX (qSeq i))
        (qSeq (i + 1)) ≤ assocSubproblemObj net aux kappa sh bX tau (assocX (qSeq i)) (qSeq i) ∧
      (∑ n, assocSurrogateExact net aux kappa sh bX (qSeq i) n) =
        ∑ n, assocCoupledObj net (qSeq i) n)) := by rfl
@[simp, grind =] theorem isInterAssocSeq_iff (tau : ℝ) (qSeq : ℕ → AssociationAllocation N) :
    IsInterAssocSeq net tau qSeq ↔ (∀ i, qSeq i ∈ assocConvexDomain net ∧
      ∑ n, assocX (qSeq i) n 0 * assocFs (qSeq i) n ≤ net.fSbsMax) ∧ (∀ i, ∃ (aux : AssocAux N)
      (kappa : Fin N → Fin 2 → ℝ) (sh : AssocShift N) (bX : Fin N → Fin 2 → ℝ), (∀ n m,
        0 < aux.alpha n m + sh.b n m ∧ 0 < aux.beta n m + sh.e n m ∧
        0 < aux.gamma n m + sh.g n m ∧ 0 < aux.delta n m + sh.h n m ∧ 0 < kappa n m + bX n m) ∧
      (∀ n, 0 < aux.eps n + sh.j n ∧ 0 < aux.zeta n + sh.l n ∧ 0 < aux.eta n + sh.q n ∧
        0 < aux.theta n + sh.z n) ∧ assocSubproblemObj net aux kappa sh bX tau (assocX (qSeq i))
        (qSeq (i + 1)) ≤ assocSubproblemObj net aux kappa sh bX tau (assocX (qSeq i)) (qSeq i) ∧
      (∑ n, assocSurrogateExact net aux kappa sh bX (qSeq i) n) =
        ∑ n, assocCoupledObj net (qSeq i) n) := by rw [isInterAssocSeq_def]
/-- Monotone descent of `penalizedCoupledObj` along any `IsInterAssocSeq` trajectory (Algorithm 5).
-/
theorem penalizedCoupledObj_interSeq_antitone {tau : ℝ} (htau : 0 ≤ tau)
    {qSeq : ℕ → AssociationAllocation N} (hSeq : IsInterAssocSeq net tau qSeq)
    (hw1 : 0 ≤ net.w1) (hw2 : 0 ≤ net.w2) (hkM : 0 ≤ net.kMbs) (hPbar : 0 ≤ net.Pbar)
    (hr0 : 0 < net.r0) (hf0 : 0 < net.f0) (hc : ∀ n, 0 ≤ net.c n) :
    Antitone (fun i ↦ penalizedCoupledObj net tau (qSeq i)) := by
  rcases (isInterAssocSeq_iff net tau qSeq).mp hSeq with ⟨hdom, hstep⟩
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rcases hstep i with ⟨aux, kappa, sh, bX, h2, h1, hsub, heq⟩
  have hmaj : ∑ n, assocCoupledObj net (qSeq (i + 1)) n ≤
      ∑ n, assocSurrogateExact net aux kappa sh bX (qSeq (i + 1)) n :=
    Finset.sum_le_sum fun n _ ↦ assocCoupledObj_le_assocSurrogateExact net aux kappa sh bX
      (hdom (i + 1)).1 n hw1 hw2 hkM hPbar hr0 hf0 (hc n) (fun m ↦ (h2 n m).1)
      (fun m ↦ (h2 n m).2.1) (fun m ↦ (h2 n m).2.2.1) (fun m ↦ (h2 n m).2.2.2.1)
      (fun m ↦ (h2 n m).2.2.2.2) (h1 n).1 (h1 n).2.1 (h1 n).2.2.1 (h1 n).2.2.2
  have hsca : -(tau * scaPenaltyTerm (assocX (qSeq (i + 1)))) ≤
      -(tau * scaLinearizedPenalty (assocX (qSeq (i + 1))) (assocX (qSeq i))) := by
    simpa [neg_mul] using neg_scaPenaltyTerm_le_neg_scaLinearizedPenalty htau
      (assocX (qSeq (i + 1))) (assocX (qSeq i))
  have hself : tau * scaLinearizedPenalty (assocX (qSeq i)) (assocX (qSeq i)) =
      tau * scaPenaltyTerm (assocX (qSeq i)) := by rw [scaLinearizedPenalty_self]
  simp only [penalizedCoupledObj_apply]; simp only [assocSubproblemObj_apply] at hsub; linarith

private noncomputable def witnessQInt : AssociationAllocation 2 :=
  (fun _ _ ↦ 1 / 2, ![1, 1], ![1, 1], ![1, 1], fun _ _ ↦ 1, ![1 / 2, 1 / 2])
private lemma witnessQInt_vals (n m : Fin 2) : assocX witnessQInt n m = 1 / 2 ∧
    assocFl witnessQInt n = 1 ∧ assocFs witnessQInt n = 1 ∧ assocP witnessQInt n = 1 ∧
    assocD witnessQInt n m = 1 ∧ assocDPrime witnessQInt n = 1 / 2 := by
  fin_cases n <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma witnessQInt_mem : witnessQInt ∈ assocConvexDomain witnessNet ∧
    ∑ n, assocX witnessQInt n 0 * assocFs witnessQInt n ≤ witnessNet.fSbsMax := by
  have hv := witnessQInt_vals
  refine ⟨(mem_assocConvexDomain_iff _ _).mpr ⟨fun n m ↦ by rw [(hv n m).1]; norm_num,
    fun n ↦ by simp [fun m ↦ (hv n m).1],
    fun n ↦ by rw [(hv n 0).2.1]; fin_cases n <;> norm_num [witnessNet],
    fun n ↦ by rw [(hv n 0).2.2.1]; norm_num,
    fun n ↦ by rw [(hv n 0).2.2.2.1]; fin_cases n <;> norm_num [witnessNet],
    fun n m ↦ by rw [(hv n m).2.2.2.2.1]; fin_cases n <;> norm_num [witnessNet],
    fun n ↦ by rw [(hv n 0).2.2.2.2.2, (hv n 0).2.2.2.2.1]; norm_num⟩,
    by simp [fun n ↦ (hv n 0).1, fun n ↦ (hv n 0).2.2.1]; norm_num [witnessNet]⟩
private lemma witnessOptAux_pos :
    (∀ n m, 0 < (exactOptimalAux witnessNet witnessQInt).alpha n m ∧
      0 < (exactOptimalAux witnessNet witnessQInt).beta n m ∧
      0 < (exactOptimalAux witnessNet witnessQInt).gamma n m ∧
      0 < (exactOptimalAux witnessNet witnessQInt).delta n m ∧
      0 < exactOptimalKappa witnessQInt n m) ∧
    (∀ n, 0 < (exactOptimalAux witnessNet witnessQInt).eps n ∧
      0 < (exactOptimalAux witnessNet witnessQInt).zeta n ∧
      0 < (exactOptimalAux witnessNet witnessQInt).eta n ∧
      0 < (exactOptimalAux witnessNet witnessQInt).theta n) := by
  have hv := witnessQInt_vals; have hp := witnessNet_pos
  have hloc (n) := localCycleCost_pos witnessNet hp.1 hp.2.1.le (by norm_num [witnessNet])
    (by rw [(hv n 0).2.1]; norm_num : 0 < assocFl witnessQInt n)
  have hsbs (n) := sbsCycleCost_pos witnessNet hp.1 hp.2.1.le (by norm_num [witnessNet])
    (by rw [(hv n 0).2.2.1]; norm_num : 0 < assocFs witnessQInt n)
  have hwire (n m) := userWirelessCost_pos witnessNet hp.1 hp.2.1.le (hp.2.2.2.1 m)
    (hp.2.2.2.2 n m) (by norm_num [witnessNet])
    (by rw [(hv n 0).2.2.2.1]; norm_num : 0 < assocP witnessQInt n)
  refine ⟨fun n m ↦ ?_, fun n ↦ ?_⟩
  · have hd3 : witnessNet.d n = 3 := by fin_cases n <;> rfl
    have hbe : 0 < (witnessNet.d n - assocD witnessQInt n m) /
        (2 * localCycleCost witnessNet witnessQInt n) := by
      rw [(hv n m).2.2.2.2.1, hd3]; have := hloc n; positivity
    have hde : 0 < assocD witnessQInt n m /
        (2 * userWirelessCost witnessNet witnessQInt n m) := by
      rw [(hv n m).2.2.2.2.1]; have := hwire n m; positivity
    have hkp : 0 < assocX witnessQInt n m / (2 * ∑ j, assocX witnessQInt j m) := by
      simp only [Fin.sum_univ_two, fun j ↦ (hv j m).1]; norm_num
    have hO0 : 0 < assocHatO witnessNet witnessQInt n m ((witnessNet.d n - assocD witnessQInt
        n m) / (2 * localCycleCost witnessNet witnessQInt n)) 0 := by
      rw [assocHatO_apply]
      exact updatedSurrogate_pos_zero (localCycleCost witnessNet · n)
        (fun q' ↦ witnessNet.d n - assocD q' n m) witnessQInt (hloc n) hbe
    have hS0 : 0 < assocHatS witnessNet witnessQInt n m (assocD witnessQInt n m /
        (2 * userWirelessCost witnessNet witnessQInt n m)) 0 := by
      rw [assocHatS_apply]
      exact updatedSurrogate_pos_zero (userWirelessCost witnessNet · n m)
        (assocD · n m) witnessQInt (hwire n m) hde
    have hX0 : 0 < assocHatX witnessQInt n m (assocX witnessQInt n m /
        (2 * ∑ j, assocX witnessQInt j m)) 0 := by
      rw [assocHatX_apply]
      exact updatedSurrogate_pos_zero (fun q' ↦ ∑ j, assocX q' j m) (assocX · n m) witnessQInt
        (by simp [fun j ↦ (hv j m).1]) hkp
    simp only [exactOptimalAux_alpha, exactOptimalAux_beta, exactOptimalAux_gamma,
      exactOptimalAux_delta, exactOptimalKappa_apply]
    exact ⟨div_pos (by rw [(hv n m).1]; norm_num) (by linarith), hbe,
      div_pos hX0 (by linarith), hde, hkp⟩
  · have hze : 0 < (assocD witnessQInt n 0 - assocDPrime witnessQInt n) /
        (2 * sbsCycleCost witnessNet witnessQInt n) := by
      rw [(hv n 0).2.2.2.2.1, (hv n 0).2.2.2.2.2]; have := hsbs n; positivity
    have hU0 : 0 < assocHatU witnessNet witnessQInt n ((assocD witnessQInt n 0 -
        assocDPrime witnessQInt n) / (2 * sbsCycleCost witnessNet witnessQInt n)) 0 := by
      rw [assocHatU_apply]
      exact updatedSurrogate_pos_zero (sbsCycleCost witnessNet · n)
        (fun q' ↦ assocD q' n 0 - assocDPrime q' n) witnessQInt (hsbs n) hze
    simp only [exactOptimalAux_eps, exactOptimalAux_zeta, exactOptimalAux_eta,
      exactOptimalAux_theta]
    exact ⟨div_pos (by rw [(hv n 0).1]; norm_num) (by linarith), hze,
      by rw [(hv n 0).1, (hv n 0).2.2.2.2.2]; norm_num,
      by rw [(hv n 1).1, (hv n 1).2.2.2.2.1]; norm_num⟩

/-- Concrete 2-user witness jointly inhabiting `IsFeasibleAssociation`, cost equivalence,
convexity of `assocSubproblemFeasibleSet` and `assocSubproblemObj`, exact majorization/recovery,
strict printed under-approximation, `IsInterAssocSeq` descent, and interior positivity. -/
theorem exists_heterogeneousEdgeNetwork_fin2 :
    ∃ (net : HeterogeneousEdgeNetwork 2) (qBin qInt : AssociationAllocation 2)
      (aux : AssocAux 2) (sh : AssocShift 2) (bX : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ),
      IsFeasibleAssociation net qBin ∧
      (∀ n, net.w1 * userTotalLatency net qBin n + net.w2 * userTotalEnergy net qBin n =
        assocCoupledObj net qBin n) ∧
      qInt ∈ assocSubproblemFeasibleSet net (fun n ↦ assocX qInt n 0 / (2 * assocFs qInt n)) 0 ∧
      (∀ n, assocSurrogateExact net (exactOptimalAux net qInt) (exactOptimalKappa qInt)
        zeroAssocShift 0 qInt n = assocCoupledObj net qInt n) ∧
      (∀ q ∈ assocConvexDomain net, ∀ n, assocCoupledObj net q n ≤
        assocSurrogateExact net (exactOptimalAux net qInt) (exactOptimalKappa qInt)
          zeroAssocShift 0 q n) ∧
      assocSurrogatePrinted net aux sh qBin 0 < assocCoupledObj net qBin 0 ∧
      Convex ℝ (assocSubproblemFeasibleSet net (fun n ↦ assocX qInt n 0 / (2 * assocFs qInt n))
        u) ∧
      ConvexOn ℝ (assocConvexDomain net)
        (assocSubproblemObj net (exactOptimalAux net qInt) (exactOptimalKappa qInt) sh bX 1
          (assocX qInt)) ∧
      (∀ n, 0 < assocDPrime qInt n ∧ 0 < assocD qInt n 1) ∧
      IsInterAssocSeq net 1 (fun _ ↦ qInt) ∧
      Antitone (fun _ : ℕ ↦ penalizedCoupledObj net 1 qInt) := by
  have hv := witnessQInt_vals; have hp := witnessOptAux_pos; have hnp := witnessNet_pos
  have hf := (isFeasibleAssociation_iff witnessNet witnessQBin).mp witnessQBin_feasible
  have hwn : 0 ≤ witnessNet.kLocal ∧ 0 ≤ witnessNet.kSbs ∧ 0 ≤ witnessNet.kMbs ∧
      0 ≤ witnessNet.Pbar ∧ 0 < witnessNet.r0 ∧ 0 < witnessNet.f0 ∧ 0 < witnessNet.sigmaSq := by
    dsimp only [witnessNet]; norm_num
  have hsh : (∀ n m, 0 ≤ witnessSh.b n m ∧ 0 ≤ witnessSh.e n m ∧ 0 ≤ witnessSh.g n m ∧
      0 ≤ witnessSh.h n m) ∧ (∀ n, 0 ≤ witnessSh.j n ∧ 0 ≤ witnessSh.l n ∧
      0 ≤ witnessSh.q n ∧ 0 ≤ witnessSh.z n) :=
    ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [witnessSh],
     fun n ↦ by fin_cases n <;> norm_num [witnessSh]⟩
  have hcp (n : Fin 2) : 0 ≤ witnessNet.c n := by linarith [hnp.2.2.1 n]
  have hfeas_eq (n : Fin 2) := weightedLatencyEnergy_eq_assocCoupledObj witnessNet witnessQBin n
    (hf.2.1 n).1.ne' (hf.2.2.2.2.2.2.1 n).ne' one_ne_zero one_ne_zero
    (fun m ↦ hnp.2.2.2.1 m |>.ne') (fun m ↦ (hf.2.2.2.2.2.2.2.2 m).ne') fun m ↦
      (Real.log_pos (by change 1 < 1 + _ * 1 / 1; linarith [(hf.2.2.2.1 n).1])).ne'
  have hsbs_eq : sbsConstraintSurrogate witnessNet
      (fun n ↦ assocX witnessQInt n 0 / (2 * assocFs witnessQInt n)) 0 witnessQInt ≤ 0 := by
    rw [sbsConstraintSurrogate_eq_of_pos witnessNet witnessQInt
      (fun n ↦ by rw [(hv n 0).1]; norm_num) (fun n ↦ by rw [(hv n 0).2.2.1]; norm_num)]
    exact sub_nonpos.mpr witnessQInt_mem.2
  have hexact_eq (n : Fin 2) := assocSurrogateExact_eq_assocCoupledObj_of_pos witnessNet n
    (fun j m ↦ by rw [(hv j m).1]; norm_num) (by rw [(hv n 0).2.1]; norm_num)
    (by rw [(hv n 0).2.2.1]; norm_num) (by rw [(hv n 0).2.2.2.1]; norm_num)
    (fun m ↦ by rw [(hv n m).2.2.2.2.1]; norm_num)
    (fun m ↦ by rw [(hv n m).2.2.2.2.1]; fin_cases n <;> norm_num [witnessNet])
    (by rw [(hv n 0).2.2.2.2.2]; norm_num)
    (by rw [(hv n 0).2.2.2.2.2, (hv n 0).2.2.2.2.1]; norm_num)
    hnp.1 hnp.2.1.le hwn.1 hwn.2.1 hnp.2.2.2.1 (hnp.2.2.2.2 n) hwn.2.2.2.2.2.2
  have hInter : IsInterAssocSeq witnessNet 1 (fun _ ↦ witnessQInt) :=
    (isInterAssocSeq_iff witnessNet 1 _).mpr ⟨fun _ ↦ witnessQInt_mem, fun _ ↦
      ⟨exactOptimalAux witnessNet witnessQInt, exactOptimalKappa witnessQInt, zeroAssocShift, 0,
        fun n m ↦ by simpa using hp.1 n m, fun n ↦ by simpa using hp.2 n, le_rfl,
        Finset.sum_congr rfl fun n _ ↦ hexact_eq n⟩⟩
  refine ⟨witnessNet, witnessQBin, witnessQInt, witnessAux, witnessSh, fun _ _ ↦ 1, fun _ ↦ 1,
    witnessQBin_feasible, hfeas_eq, ⟨witnessQInt_mem.1, hsbs_eq⟩, hexact_eq, ?_,
    witness_printed_lt, (convex_assocSubproblemFeasibleSet witnessNet _ _ fun n ↦ by
      rw [(hv n 0).1, (hv n 0).2.2.1]; norm_num).1, ?_,
    fun n ↦ ⟨by rw [(hv n 0).2.2.2.2.2]; norm_num, by rw [(hv n 1).2.2.2.2.1]; norm_num⟩,
    hInter, penalizedCoupledObj_interSeq_antitone witnessNet zero_le_one hInter hnp.1.le hnp.2.1.le
      hwn.2.2.1 hwn.2.2.2.1 hwn.2.2.2.2.1 hwn.2.2.2.2.2.1 hcp⟩
  · intro q hq n
    refine assocCoupledObj_le_assocSurrogateExact witnessNet _ _ zeroAssocShift 0 hq n hnp.1.le
      hnp.2.1.le hwn.2.2.1 hwn.2.2.2.1 hwn.2.2.2.2.1 hwn.2.2.2.2.2.1 (hcp n)
      (fun m ↦ by rw [zeroAssocShift_b, add_zero]; exact (hp.1 n m).1)
      (fun m ↦ by rw [zeroAssocShift_e, add_zero]; exact (hp.1 n m).2.1)
      (fun m ↦ by rw [zeroAssocShift_g, add_zero]; exact (hp.1 n m).2.2.1)
      (fun m ↦ by rw [zeroAssocShift_h, add_zero]; exact (hp.1 n m).2.2.2.1)
      (fun m ↦ by simp only [Pi.zero_apply, add_zero]; exact (hp.1 n m).2.2.2.2)
      (by rw [zeroAssocShift_j, add_zero]; exact (hp.2 n).1)
      (by rw [zeroAssocShift_l, add_zero]; exact (hp.2 n).2.1)
      (by rw [zeroAssocShift_q, add_zero]; exact (hp.2 n).2.2.1)
      (by rw [zeroAssocShift_z, add_zero]; exact (hp.2 n).2.2.2)
  · exact convexOn_assocSubproblemObj witnessNet _ _ _ _ 1 (assocX witnessQInt) hnp.1.le
      hnp.2.1.le hwn.1 hwn.2.1 hwn.2.2.1 hwn.2.2.2.1 hwn.2.2.2.2.1 hwn.2.2.2.2.2.1 hcp
      hnp.2.2.2.1 hnp.2.2.2.2 hwn.2.2.2.2.2.2
      (fun n m ↦ add_pos_of_pos_of_nonneg (hp.1 n m).1 (hsh.1 n m).1)
      (fun n m ↦ add_pos_of_pos_of_nonneg (hp.1 n m).2.1 (hsh.1 n m).2.1)
      (fun n m ↦ add_pos_of_pos_of_nonneg (hp.1 n m).2.2.1 (hsh.1 n m).2.2.1)
      (fun n m ↦ add_pos_of_pos_of_nonneg (hp.1 n m).2.2.2.1 (hsh.1 n m).2.2.2)
      (fun n m ↦ add_pos_of_pos_of_nonneg (hp.1 n m).2.2.2.2 zero_le_one)
      (fun n ↦ add_pos_of_pos_of_nonneg (hp.2 n).1 (hsh.2 n).1)
      (fun n ↦ add_pos_of_pos_of_nonneg (hp.2 n).2.1 (hsh.2 n).2.1)
      (fun n ↦ add_pos_of_pos_of_nonneg (hp.2 n).2.2.1 (hsh.2 n).2.2.1)
      (fun n ↦ add_pos_of_pos_of_nonneg (hp.2 n).2.2.2 (hsh.2 n).2.2.2)
end SubproblemAndAlgorithms
end Papers.arxiv_2312_06202
