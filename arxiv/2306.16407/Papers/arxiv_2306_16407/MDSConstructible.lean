module

/- Source paper attribution (adapted work):
   Adapted from: Alessandro Neri and Mima Stanojkovski, "A proof of the Etzion-Silberstein
   conjecture for monotone and MDS-constructible Ferrers diagrams", arXiv:2306.16407,
   https://arxiv.org/abs/2306.16407 (J. Combin. Theory Ser. A, 2024;
   https://doi.org/10.1016/j.jcta.2024.105937). Copyright © 2024 Alessandro Neri and Mima
   Stanojkovski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Papers.arxiv_2306_16407.MonotoneConvex

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2306_16407.MDSCombinatorics
import Papers.arxiv_2306_16407.MonotoneMFD

/-!
# The Etzion–Silberstein Conjecture for MDS-Constructible Pairs

This module proves the main theorem of Section 4.3 of Neri and Stanojkovski
(`arXiv:2306.16407`): every MDS-constructible pair $(\mathcal{D}, d)$ satisfies the
Etzion–Silberstein conjecture over every finite field $\mathbb{F}$, without any lower bound on
$|\mathbb{F}|$.

Combining the diagonal sandwich decomposition (`FerrersDiagram.exists_mds_sandwich`), the
unconditional construction of MFD codes for strictly monotone Ferrers diagrams
(`etzionSilbersteinConjectureFor_of_isStrictlyMonotone`), and the subdiagram transfer criteria
(`IsMFDCode.inf_matrixSpace` and `IsMFDCode.of_le_of_nuMin_eq`), we obtain an unconditional
$[\mathcal{D}, \nu_{\min}(\mathcal{D}, d), d]_{\mathbb{F}}$ MFD code for every MDS-constructible
pair $(\mathcal{D}, d)$ with $1 \le d \le n$ over every finite field $\mathbb{F}$, together with
its rational lift over $\mathbb{Q}$ and concrete small-field instances beyond the classical
large-field MDS threshold.

## Main declarations

* `RankMetric.etzionSilbersteinConjectureFor_of_isMDSConstructible`: main theorem establishing
  the Etzion–Silberstein conjecture for every MDS-constructible pair $(\mathcal{D}, d)$ with
  $1 \le d \le n$ over every finite field $\mathbb{F}$.
* `RankMetric.etzionSilbersteinConjectureFor_rat_of_isMDSConstructible`: rational lift yielding
  an MFD code over $\mathbb{Q}$ for every MDS-constructible pair $(\mathcal{D}, d)$.
* `RankMetric.exists_mfdCode_example_mds_f2`: concrete $[\mathcal{D}, 9, 4]_{\mathbb{F}_2}$ MFD
  code for $\mathcal{D} = (0, 2, 2, 3, 3, 5, 6, 8)$ over $\mathbb{F}_2$.
* `RankMetric.exists_mfdCode_upperTriangular_six_four_f2`: concrete
  $[\mathcal{T}_6, 6, 4]_{\mathbb{F}_2}$ MFD code of $6 \times 6$ upper triangular matrices over
  $\mathbb{F}_2$.

## Source correspondence

* `main.tex`:
  - `\label{thm:MDS-constr-column}`:
    `RankMetric.etzionSilbersteinConjectureFor_of_isMDSConstructible`
  - `\label{rmk:Q}` (applied to `\label{thm:MDS-constr-column}`):
    `RankMetric.etzionSilbersteinConjectureFor_rat_of_isMDSConstructible`
  - `\label{ex:Th17}`: `RankMetric.exists_mfdCode_example_mds_f2`
  - Section 4.2 worked example (`\mathcal{T}_6`, $d = 4$, $\mathbb{F}_2$):
    `RankMetric.exists_mfdCode_upperTriangular_six_four_f2`

## Formalization Notes

None.
-/

@[expose] public section

namespace RankMetric

/-- Every MDS-constructible pair $(\mathcal{D}, d)$ with $1 \le d \le n$ admits a
$[\mathcal{D}, \nu_{\min}(\mathcal{D}, d), d]_{\mathbb{F}}$ maximum Ferrers diagram code over
every finite field $\mathbb{F}$, with no restriction on $|\mathbb{F}|$. -/
theorem etzionSilbersteinConjectureFor_of_isMDSConstructible {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (F : Type*) [Field F] [Finite F] {D : FerrersDiagram n} (hMDS : D.IsMDSConstructible d) :
    EtzionSilbersteinConjectureFor F D d := by
  rcases Nat.eq_zero_or_pos (D.nuMin d) with hzero | hpos
  · exact etzionSilbersteinConjectureFor_of_nuMin_eq_zero F D hzero
  · obtain ⟨D', D'', hD'_le_D, hD'_le_D'', hD''_sm, hnu_eq, hnu_sub⟩ :=
      D.exists_mds_sandwich hd hdn hMDS hpos
    obtain ⟨C'', hC''⟩ := etzionSilbersteinConjectureFor_of_isStrictlyMonotone hd hdn F hD''_sm
    have hC' : IsMFDCode F D' d (C'' ⊓ D'.matrixSpace F) :=
      hC''.inf_matrixSpace hd hD'_le_D'' hnu_sub
    exact ⟨C'' ⊓ D'.matrixSpace F, hC'.of_le_of_nuMin_eq hD'_le_D hnu_eq.symm⟩

/-- Lifting from $\mathbb{F}_2$ to $\mathbb{Q}$: every MDS-constructible pair $(\mathcal{D}, d)$
with $1 \le d \le n$ admits a $[\mathcal{D}, \nu_{\min}(\mathcal{D}, d), d]_{\mathbb{Q}}$ MFD
code over $\mathbb{Q}$. -/
theorem etzionSilbersteinConjectureFor_rat_of_isMDSConstructible {n d : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ n) {D : FerrersDiagram n} (hMDS : D.IsMDSConstructible d) :
    EtzionSilbersteinConjectureFor ℚ D d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact etzionSilbersteinConjectureFor_rat_of_zmod (p := 2) hd
    (etzionSilbersteinConjectureFor_of_isMDSConstructible hd hdn (ZMod 2) hMDS)

/-- Concrete intended-domain witness over $\mathbb{F}_2$ for the MDS-constructible diagram
$\mathcal{D} = (0, 2, 2, 3, 3, 5, 6, 8)$ at distance $d = 4$: there exists a $9$-dimensional MFD
code $C \le \mathbb{F}_2^{\mathcal{D}}$ of minimum rank distance $4$, even though
$|\mathbb{F}_2| = 2 < 7$. -/
theorem exists_mfdCode_example_mds_f2 :
    let D := FerrersDiagram.ofColHeight ![0, 2, 2, 3, 3, 5, 6, 8] (by decide)
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 8) (Fin 8) (ZMod 2)),
      IsFerrersCode (ZMod 2) D 9 4 C ∧ IsMFDCode (ZMod 2) D 4 C := by
  intro D
  have hEx := FerrersDiagram.example_mds_sandwich
  have hMDS : D.IsMDSConstructible 4 := hEx.1
  have hnu : D.nuMin 4 = 9 := hEx.2.2.1
  obtain ⟨C, hC⟩ :=
    etzionSilbersteinConjectureFor_of_isMDSConstructible (by omega) (by omega) (ZMod 2) hMDS
  refine ⟨C, ?_, hC⟩
  simpa [isMFDCode_iff, hnu] using hC

/-- Concrete intended-domain witness over $\mathbb{F}_2$ for $6 \times 6$ upper triangular
matrices at minimum rank distance $d = 4$: there exists a $[\mathcal{T}_6, 6, 4]_{\mathbb{F}_2}$
MFD code. -/
theorem exists_mfdCode_upperTriangular_six_four_f2 :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 6) (Fin 6) (ZMod 2)),
      IsFerrersCode (ZMod 2) (FerrersDiagram.upperTriangular 6) 6 4 C ∧
        IsMFDCode (ZMod 2) (FerrersDiagram.upperTriangular 6) 4 C := by
  have hnu : (FerrersDiagram.upperTriangular 6).nuMin 4 = 6 := by
    rw [FerrersDiagram.nuMin_upperTriangular (by omega) (by omega)]
  obtain ⟨C, hC⟩ :=
    etzionSilbersteinConjectureFor_upperTriangular (n := 6) (d := 4) (by omega) (by omega) (ZMod 2)
  refine ⟨C, ?_, hC⟩
  simpa [isMFDCode_iff, hnu] using hC

end RankMetric
