module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.Simulatability
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
# Probe Isolating Non-Interference (PINI) and Composability

This module formalizes Section 3.4 (`main.tex:470-505`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

## Main definitions

* `Papers.arxiv_2303_00580.DomainGadget`: a `t`-domain masking gadget in `FinProbVectR`
  with `mIn` input shares per domain, `mOut` output shares per domain, and `mInt` internal probes.
* `Papers.arxiv_2303_00580.domainInputWires`, `domainOutputProbeWires`: wire index sets
  corresponding to share-domain subsets and internal probe sets.
* `Papers.arxiv_2303_00580.ReceivesEraseOn`, `ErasedDomainCount`: predicates asserting that
  the input domains in `E` (resp. at least `k` input domains) receive erase morphisms ($R_q(k)$,
  `main.tex:474-476`).
* `Papers.arxiv_2303_00580.IsErasePINI`, `IsStrongPINI`: the erase-propagation PINI predicate
  $p_q + o_q < t \implies R_q(t - (p_q + o_q))$ (`main.tex:481`) and Cassiers–Standaert
  domain-isolating PINI (`main.tex:472`).
* `Papers.arxiv_2303_00580.DomainGadget.comp`: sequential composition $f \circ g$ of
  compatible `t`-domain gadgets preserving all internal probes.
* `Papers.arxiv_2303_00580.maskedXorGadget`, `refresh2Gadget`: positive PINI witnesses.
* `Papers.arxiv_2303_00580.domMulGadget`: 2-domain DOM multiplication gadget
  (`main.tex:495-505`, `fig:cassiers`).

## Main results

* `IsStrongPINI.toIsErasePINI`: domain-isolating PINI implies erase-count PINI.
* `isErasePINI_comp`, `isStrongPINI_comp`: composability of both PINI notions under sequential
  composition $f \circ g$ (`main.tex:482-493`).
* `isStrongPINI_maskedXorGadget`, `isStrongPINI_refresh2Gadget`,
  `isErasePINI_refresh2_comp_maskedXor`: non-vacuity witnesses on nontrivial randomized gadgets.
* `domMulGadget_correct`, `not_isErasePINI_domMulGadget`, `not_isStrongPINI_domMulGadget`:
  DOM multiplication preserves masked multiplication yet fails PINI under a single internal probe
  (`main.tex:495-505`).
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory CategoryTheory.MonoidalCategory Cslib Cslib.BitString
  Cslib.Probability.PMF Finset
open scoped BigOperators

/-! ### Domain Wire Indexing and Masking Gadgets -/

/-- Input (or output) wire indices belonging to the share domains in `D : Finset (Fin t)`,
when each of the `t` share domains carries `m` wires. -/
def domainInputWires (t m : ℕ) (D : Finset (Fin t)) : Finset (Fin (t * m)) :=
  (D ×ˢ (Finset.univ : Finset (Fin m))).map finProdFinEquiv.toEmbedding

theorem mem_domainInputWires {t m : ℕ} {D : Finset (Fin t)} {w : Fin (t * m)} :
    w ∈ domainInputWires t m D ↔ (finProdFinEquiv.symm w).1 ∈ D := by
  simp only [domainInputWires, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp [hp]
  · intro h
    exact ⟨finProdFinEquiv.symm w, h, finProdFinEquiv.apply_symm_apply w⟩

theorem finProdFinEquiv_mem_domainInputWires {t m : ℕ} {D : Finset (Fin t)}
    (d : Fin t) (k : Fin m) :
    finProdFinEquiv (d, k) ∈ domainInputWires t m D ↔ d ∈ D := by
  rw [mem_domainInputWires, Equiv.symm_apply_apply]

/-- Combined output-domain and internal-probe wire subset of `Fin (t * mOut + mInt)`. -/
def domainOutputProbeWires (t mOut mInt : ℕ)
    (O : Finset (Fin t)) (P : Finset (Fin mInt)) : Finset (Fin (t * mOut + mInt)) :=
  (domainInputWires t mOut O).map (Fin.castAddEmb mInt) ∪
    P.map (Fin.natAddEmb (t * mOut))

theorem castAdd_mem_domainOutputProbeWires {t mOut mInt : ℕ}
    {O : Finset (Fin t)} {P : Finset (Fin mInt)} (w : Fin (t * mOut)) :
    Fin.castAdd mInt w ∈ domainOutputProbeWires t mOut mInt O P ↔
      w ∈ domainInputWires t mOut O := by
  simp only [domainOutputProbeWires, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro (⟨w', hw', heq⟩ | ⟨p, _, heq⟩)
    · have : w' = w := Fin.ext (by simpa [Fin.ext_iff] using heq)
      exact this ▸ hw'
    · exfalso
      have hlt : w.val < t * mOut := w.isLt
      have hval : t * mOut + p.val = w.val := by simpa [Fin.ext_iff] using heq
      omega
  · intro hw
    exact Or.inl ⟨w, hw, rfl⟩

theorem natAdd_mem_domainOutputProbeWires {t mOut mInt : ℕ}
    {O : Finset (Fin t)} {P : Finset (Fin mInt)} (p : Fin mInt) :
    Fin.natAdd (t * mOut) p ∈ domainOutputProbeWires t mOut mInt O P ↔ p ∈ P := by
  simp only [domainOutputProbeWires, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro (⟨w, _, heq⟩ | ⟨p', hp', heq⟩)
    · exfalso
      have hlt : w.val < t * mOut := w.isLt
      have hval : w.val = t * mOut + p.val := by simpa [Fin.ext_iff] using heq
      omega
    · have : p' = p := Fin.ext (by
        have hval : t * mOut + p'.val = t * mOut + p.val := by simpa [Fin.ext_iff] using heq
        omega)
      exact this ▸ hp'
  · intro hp
    exact Or.inr ⟨p, hp, rfl⟩

/-- A `t`-domain masking gadget in `FinProbVectR` with `mIn` input shares per domain,
`mOut` output shares per domain, and `mInt` observable internal probe wires (`main.tex:472-481`). -/
@[ext]
structure DomainGadget (t mIn mOut mInt : ℕ) where
  /-- Underlying `FinProbVectR` morphism mapping `t * mIn` domain inputs to
  `t * mOut` domain outputs and `mInt` internal probes. -/
  hom : (⟨t * mIn⟩ : FinProbVectR) ⟶ ⟨t * mOut + mInt⟩

/-! ### Erase-Propagation PINI and Domain-Isolating PINI (§3.4) -/

/-- Input domains in `E` receive erase morphisms when observing output domains `O` and internal
probes `P` (`main.tex:474`): the restricted gadget is simulatable using only input domains
in `Eᶜ`. -/
def ReceivesEraseOn {t mIn mOut mInt : ℕ} (G : DomainGadget t mIn mOut mInt)
    (O : Finset (Fin t)) (P : Finset (Fin mInt)) (E : Finset (Fin t)) : Prop :=
  SimulatableOn
    (G.hom ≫ eraseMask (domainOutputProbeWires t mOut mInt O P))
    (domainInputWires t mIn Eᶜ)

/-- Predicate $R_q(k)$ (`main.tex:476`): at least `k` input domains of gadget `G` receive erase
morphisms when observing output domains `O` and internal probes `P`. -/
def ErasedDomainCount {t mIn mOut mInt : ℕ} (G : DomainGadget t mIn mOut mInt)
    (O : Finset (Fin t)) (P : Finset (Fin mInt)) (k : ℕ) : Prop :=
  ∃ E : Finset (Fin t), k ≤ E.card ∧ ReceivesEraseOn G O P E

/-- **Erase-propagation PINI** (`main.tex:481`):
whenever $p_q + o_q < t$, at least $t - (p_q + o_q)$ input domains receive erase morphisms. -/
def IsErasePINI {t mIn mOut mInt : ℕ} (G : DomainGadget t mIn mOut mInt) : Prop :=
  ∀ (O : Finset (Fin t)) (P : Finset (Fin mInt)),
    P.card + O.card < t → ErasedDomainCount G O P (t - (P.card + O.card))

/-- **Domain-isolating (Cassiers–Standaert) PINI** (`main.tex:472`):
for any output-domain set `O` and internal probe set `P`, there exists a set `A` of at most
`|P|` share domains such that all input domains outside `O ∪ A` receive erase morphisms. -/
def IsStrongPINI {t mIn mOut mInt : ℕ} (G : DomainGadget t mIn mOut mInt) : Prop :=
  ∀ (O : Finset (Fin t)) (P : Finset (Fin mInt)),
    ∃ A : Finset (Fin t), A.card ≤ P.card ∧ ReceivesEraseOn G O P (O ∪ A)ᶜ

/-- Domain-isolating PINI implies erase-propagation PINI. -/
theorem IsStrongPINI.toIsErasePINI {t mIn mOut mInt : ℕ} {G : DomainGadget t mIn mOut mInt}
    (h : IsStrongPINI G) : IsErasePINI G := by
  intro O P _
  rcases h O P with ⟨A, hA, herase⟩
  refine ⟨(O ∪ A)ᶜ, ?_, herase⟩
  rw [Finset.card_compl, Fintype.card_fin]
  have hunion : (O ∪ A).card ≤ O.card + A.card := Finset.card_union_le O A
  omega

/-! ### Sequential Composition of Domain Gadgets and PINI Composability -/

/-- Deterministic wire permutation reordering `((t * mOut + mIntF) + mIntG)` into
`(t * mOut + (mIntG + mIntF))` (keeping domain outputs first, then `g`'s probes, then `f`'s
probes). -/
def compReorder (t mOut mIntG mIntF : ℕ)
    (w : BitString ((t * mOut + mIntF) + mIntG)) :
    BitString (t * mOut + (mIntG + mIntF)) :=
  fun i ↦
    if h1 : i.val < t * mOut then
      bitLeft (bitLeft w) ⟨i.val, h1⟩
    else if h2 : i.val - t * mOut < mIntG then
      bitRight w ⟨i.val - t * mOut, h2⟩
    else
      bitRight (bitLeft w) ⟨i.val - t * mOut - mIntG, by omega⟩

/-- Sequential composition $f \circ g$ of two `t`-domain gadgets (`main.tex:482-493`):
`g`'s `t * mMid` domain outputs feed directly into `f`'s `t * mMid` domain inputs, while both
gadgets' internal probes are exposed. -/
noncomputable def DomainGadget.comp {t mIn mMid mOut mIntG mIntF : ℕ}
    (f : DomainGadget t mMid mOut mIntF) (g : DomainGadget t mIn mMid mIntG) :
    DomainGadget t mIn mOut (mIntG + mIntF) where
  hom :=
    g.hom ≫ (f.hom ⊗ₘ 𝟙 (⟨mIntG⟩ : FinProbVectR)) ≫
      FinProbVectR.ofFun (compReorder t mOut mIntG mIntF)

private theorem compReorder_castAdd {t mOut mIntG mIntF : ℕ}
    (y : BitString (t * mOut + mIntF)) (q : BitString mIntG) (k : Fin (t * mOut)) :
    compReorder t mOut mIntG mIntF (bitAppend y q) (Fin.castAdd (mIntG + mIntF) k) =
      y (Fin.castAdd mIntF k) := by
  have hk : (Fin.castAdd (mIntG + mIntF) k).val < t * mOut := k.isLt
  simp only [compReorder, hk, ↓reduceDIte, bitLeft_bitAppend, bitLeft_apply]
  rfl

private theorem compReorder_natAdd_left {t mOut mIntG mIntF : ℕ}
    (y : BitString (t * mOut + mIntF)) (q : BitString mIntG) (p : Fin mIntG) :
    compReorder t mOut mIntG mIntF (bitAppend y q)
        (Fin.natAdd (t * mOut) (Fin.castAdd mIntF p)) = q p := by
  have h1 : ¬ (Fin.natAdd (t * mOut) (Fin.castAdd mIntF p)).val < t * mOut := by
    simp [Fin.val_natAdd]
  have h2 : (Fin.natAdd (t * mOut) (Fin.castAdd mIntF p)).val - t * mOut < mIntG := by
    simp [Fin.val_natAdd, Fin.val_castAdd, p.isLt]
  simp only [compReorder, h1, h2, ↓reduceDIte, bitRight_bitAppend]
  apply congrArg q
  ext
  simp [Fin.val_natAdd, Fin.val_castAdd]

private theorem compReorder_natAdd_right {t mOut mIntG mIntF : ℕ}
    (y : BitString (t * mOut + mIntF)) (q : BitString mIntG) (p : Fin mIntF) :
    compReorder t mOut mIntG mIntF (bitAppend y q)
        (Fin.natAdd (t * mOut) (Fin.natAdd mIntG p)) = y (Fin.natAdd (t * mOut) p) := by
  have h1 : ¬ (Fin.natAdd (t * mOut) (Fin.natAdd mIntG p)).val < t * mOut := by
    simp [Fin.val_natAdd]
  have h2 : ¬ (Fin.natAdd (t * mOut) (Fin.natAdd mIntG p)).val - t * mOut < mIntG := by
    simp [Fin.val_natAdd]
  simp only [compReorder, h1, h2, ↓reduceDIte, bitLeft_bitAppend, bitRight_apply]
  apply congrArg y
  ext
  simp [Fin.val_natAdd]

/-- Split a probe set `P ⊆ Fin (mIntG + mIntF)` into `g`'s probes and `f`'s probes. -/
private def splitProbesLeft {mIntG mIntF : ℕ} (P : Finset (Fin (mIntG + mIntF))) :
    Finset (Fin mIntG) :=
  Finset.univ.filter fun p ↦ Fin.castAdd mIntF p ∈ P

private def splitProbesRight {mIntG mIntF : ℕ} (P : Finset (Fin (mIntG + mIntF))) :
    Finset (Fin mIntF) :=
  Finset.univ.filter fun p ↦ Fin.natAdd mIntG p ∈ P

private theorem card_splitProbes {mIntG mIntF : ℕ} (P : Finset (Fin (mIntG + mIntF))) :
    (splitProbesLeft P).card + (splitProbesRight P).card = P.card := by
  have hdisj : Disjoint
      ((splitProbesLeft P).map (Fin.castAddEmb mIntF))
      ((splitProbesRight P).map (Fin.natAddEmb mIntG)) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hxL hxR
    rcases hxL with ⟨a, _, rfl⟩
    rcases hxR with ⟨b, _, heq⟩
    have hlt := a.isLt
    have hval : mIntG + b.val = a.val := by simpa [Fin.ext_iff] using heq
    omega
  have hunion :
      (splitProbesLeft P).map (Fin.castAddEmb mIntF) ∪
        (splitProbesRight P).map (Fin.natAddEmb mIntG) = P := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      splitProbesLeft, splitProbesRight, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
    · constructor
      · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
        · exact heq ▸ ha'
        · exfalso
          have hlt := a.isLt
          have hval : mIntG + b'.val = a.val := by simpa [Fin.ext_iff] using heq
          omega
      · intro ha
        exact Or.inl ⟨a, ha, rfl⟩
    · constructor
      · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
        · exfalso
          have hlt := a'.isLt
          have hval : a'.val = mIntG + b.val := by simpa [Fin.ext_iff] using heq
          omega
        · exact heq ▸ hb'
      · intro hb
        exact Or.inr ⟨b, hb, rfl⟩
  conv_rhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Core erase-propagation step across sequential composition `f.comp g`:
if `f` receives erases on `E_f` for `(O, P_f)` and `g` receives erases on `E_g` for
`(E_fᶜ, P_g)`, then `f.comp g` receives erases on `E_g` for `(O, P)`. -/
private theorem receivesEraseOn_comp_of_split {t mIn mMid mOut mIntG mIntF : ℕ}
    (f : DomainGadget t mMid mOut mIntF) (g : DomainGadget t mIn mMid mIntG)
    (O : Finset (Fin t)) (P : Finset (Fin (mIntG + mIntF)))
    (E_f E_g : Finset (Fin t))
    (hf : ReceivesEraseOn f O (splitProbesRight P) E_f)
    (hg : ReceivesEraseOn g E_fᶜ (splitProbesLeft P) E_g) :
    ReceivesEraseOn (f.comp g) O P E_g := by
  let S_out := domainOutputProbeWires t mOut (mIntG + mIntF) O P
  let S_f := domainOutputProbeWires t mOut mIntF O (splitProbesRight P)
  let S_mid := domainOutputProbeWires t mMid mIntG E_fᶜ (splitProbesLeft P)
  let M₂ : (⟨t * mMid + mIntG⟩ : FinProbVectR) ⟶ ⟨S_out.card⟩ :=
    (f.hom ⊗ₘ 𝟙 (⟨mIntG⟩ : FinProbVectR)) ≫
      FinProbVectR.ofFun (compReorder t mOut mIntG mIntF) ≫ eraseMask S_out
  have hM₂ : SimulatableOn M₂ S_mid := by
    rw [simulatableOn_iff_kernel_eq]
    intro z z' hagree
    have hLeft : ∀ w ∈ domainInputWires t mMid E_fᶜ, bitLeft z w = bitLeft z' w := by
      intro w hw
      rw [bitLeft_apply, bitLeft_apply]
      have hmem : Fin.castAdd mIntG w ∈ S_mid :=
        (castAdd_mem_domainOutputProbeWires w).mpr hw
      exact hagree (Fin.castAdd mIntG w) hmem
    have hRight : ∀ p ∈ splitProbesLeft P, bitRight z p = bitRight z' p := by
      intro p hp
      rw [bitRight_apply, bitRight_apply]
      have hmem : Fin.natAdd (t * mMid) p ∈ S_mid :=
        (natAdd_mem_domainOutputProbeWires p).mpr hp
      exact hagree (Fin.natAdd (t * mMid) p) hmem
    -- Express M₂.toKernel u as a map of the (O, P_f)-marginal of f.hom.toKernel (bitLeft u)
    -- combined with bitRight u restricted to P_g.
    let combine : BitString S_f.card → BitString (splitProbesLeft P).card →
        BitString S_out.card :=
      fun yf qg k ↦
        let idx := S_out.orderEmbOfFin rfl k
        if h1 : idx.val < t * mOut then
          subBitPad S_f yf (Fin.castAdd mIntF ⟨idx.val, h1⟩)
        else if h2 : idx.val - t * mOut < mIntG then
          subBitPad (splitProbesLeft P) qg ⟨idx.val - t * mOut, h2⟩
        else
          subBitPad S_f yf (Fin.natAdd (t * mOut) ⟨idx.val - t * mOut - mIntG, by omega⟩)
    have hM₂_eval : ∀ u : BitString (t * mMid + mIntG),
        M₂.toKernel u =
          ((f.hom ≫ eraseMask S_f).toKernel (bitLeft u)).map fun yf ↦
            combine yf (subBitProj (splitProbesLeft P) (bitRight u)) := by
      intro u
      simp only [M₂, FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.id_toKernel, FinProbVectR.ofFun_toKernel, eraseMask_toKernel,
        kernelTensor_apply, indepProdPMF_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      congr 1
      funext y
      congr 1
      funext k
      have hkmem : S_out.orderEmbOfFin rfl k ∈ S_out := Finset.orderEmbOfFin_mem S_out rfl k
      simp only [subBitProj_apply, combine]
      let idx := S_out.orderEmbOfFin rfl k
      have hkmem' : idx ∈ S_out := hkmem
      change compReorder t mOut mIntG mIntF (bitAppend y (bitRight u)) idx = _
      by_cases h1 : idx.val < t * mOut
      · have hidx : idx = Fin.castAdd (mIntG + mIntF) ⟨idx.val, h1⟩ := by ext; simp
        have hmem_in : (⟨idx.val, h1⟩ : Fin (t * mOut)) ∈ domainInputWires t mOut O := by
          rw [hidx] at hkmem'
          exact (castAdd_mem_domainOutputProbeWires _).mp hkmem'
        have hmem_f : Fin.castAdd mIntF ⟨idx.val, h1⟩ ∈ S_f :=
          (castAdd_mem_domainOutputProbeWires _).mpr hmem_in
        have h1' : ((S_out.orderEmbOfFin rfl k).val) < t * mOut := h1
        simp only [h1', ↓reduceDIte]
        rw [subBitPad_subBitProj_mem S_f y hmem_f]
        conv_lhs => rw [hidx]
        rw [compReorder_castAdd]
      · by_cases h2 : idx.val - t * mOut < mIntG
        · let pG : Fin mIntG := ⟨idx.val - t * mOut, h2⟩
          have hidx : idx = Fin.natAdd (t * mOut) (Fin.castAdd mIntF pG) := by
            ext; simp [pG]; omega
          have hmem_P : Fin.castAdd mIntF pG ∈ P := by
            rw [hidx] at hkmem'
            exact (natAdd_mem_domainOutputProbeWires _).mp hkmem'
          have hmem_g : pG ∈ splitProbesLeft P := by
            simp [splitProbesLeft, hmem_P]
          have h1' : ¬ ((S_out.orderEmbOfFin rfl k).val) < t * mOut := h1
          have h2' : ((S_out.orderEmbOfFin rfl k).val) - t * mOut < mIntG := h2
          simp only [h1', h2', ↓reduceDIte]
          rw [subBitPad_subBitProj_mem (splitProbesLeft P) _ hmem_g]
          conv_lhs => rw [hidx]
          rw [compReorder_natAdd_left]
        · let pF : Fin mIntF := ⟨idx.val - t * mOut - mIntG, by omega⟩
          have hidx : idx = Fin.natAdd (t * mOut) (Fin.natAdd mIntG pF) := by
            ext; simp [pF]; omega
          have hmem_P : Fin.natAdd mIntG pF ∈ P := by
            rw [hidx] at hkmem'
            exact (natAdd_mem_domainOutputProbeWires _).mp hkmem'
          have hmem_pf : pF ∈ splitProbesRight P := by
            simp [splitProbesRight, hmem_P]
          have hmem_f : Fin.natAdd (t * mOut) pF ∈ S_f :=
            (natAdd_mem_domainOutputProbeWires _).mpr hmem_pf
          have h1' : ¬ ((S_out.orderEmbOfFin rfl k).val) < t * mOut := h1
          have h2' : ¬ ((S_out.orderEmbOfFin rfl k).val) - t * mOut < mIntG := h2
          simp only [h1', h2', ↓reduceDIte]
          rw [subBitPad_subBitProj_mem S_f y hmem_f]
          conv_lhs => rw [hidx]
          rw [compReorder_natAdd_right]
    rw [hM₂_eval z, hM₂_eval z']
    have hf_ni := (simulatableOn_iff_kernel_eq _ _).mp hf
    have hfeq := hf_ni (bitLeft z) (bitLeft z') hLeft
    have hgeq : subBitProj (splitProbesLeft P) (bitRight z) =
        subBitProj (splitProbesLeft P) (bitRight z') :=
      (subBitProj_eq_iff _ _ _).mpr hRight
    rw [hfeq, hgeq]
  have hcomp :
      (f.comp g).hom ≫ eraseMask S_out = g.hom ≫ M₂ := by
    simp only [DomainGadget.comp, M₂, Category.assoc]
  unfold ReceivesEraseOn
  rw [hcomp]
  exact simulatableOn_comp_factor hM₂ hg

/-- **PINI composability (`main.tex:482-493`)**:
the sequential composition $f \circ g$ of two erase-propagation PINI gadgets is again
erase-propagation PINI. -/
theorem isErasePINI_comp {t mIn mMid mOut mIntG mIntF : ℕ}
    {f : DomainGadget t mMid mOut mIntF} {g : DomainGadget t mIn mMid mIntG}
    (hf : IsErasePINI f) (hg : IsErasePINI g) :
    IsErasePINI (f.comp g) := by
  intro O P hlt
  have hcard : (splitProbesLeft P).card + (splitProbesRight P).card = P.card :=
    card_splitProbes P
  have hf_lt : (splitProbesRight P).card + O.card < t := by omega
  rcases hf O (splitProbesRight P) hf_lt with ⟨E_f, hEf_card, hEf_erase⟩
  have hOg_card : E_fᶜ.card ≤ (splitProbesRight P).card + O.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hg_lt : (splitProbesLeft P).card + E_fᶜ.card < t := by omega
  rcases hg E_fᶜ (splitProbesLeft P) hg_lt with ⟨E_g, hEg_card, hEg_erase⟩
  refine ⟨E_g, ?_, receivesEraseOn_comp_of_split f g O P E_f E_g hEf_erase hEg_erase⟩
  omega

/-- **Strong (domain-isolating) PINI composability** (`main.tex:472, 482-493`):
the sequential composition $f \circ g$ of two domain-isolating PINI gadgets is again
domain-isolating PINI. -/
theorem isStrongPINI_comp {t mIn mMid mOut mIntG mIntF : ℕ}
    {f : DomainGadget t mMid mOut mIntF} {g : DomainGadget t mIn mMid mIntG}
    (hf : IsStrongPINI f) (hg : IsStrongPINI g) :
    IsStrongPINI (f.comp g) := by
  intro O P
  have hcard : (splitProbesLeft P).card + (splitProbesRight P).card = P.card :=
    card_splitProbes P
  rcases hf O (splitProbesRight P) with ⟨A_f, hAf_card, hAf_erase⟩
  rcases hg (O ∪ A_f) (splitProbesLeft P) with ⟨A_g, hAg_card, hAg_erase⟩
  refine ⟨A_f ∪ A_g, ?_, ?_⟩
  · exact (Finset.card_union_le A_f A_g).trans (by omega)
  · have hcc : (O ∪ A_f)ᶜᶜ = O ∪ A_f := compl_compl (O ∪ A_f)
    have hunion : O ∪ (A_f ∪ A_g) = (O ∪ A_f) ∪ A_g := (Finset.union_assoc O A_f A_g).symm
    rw [hunion]
    exact receivesEraseOn_comp_of_split f g O P (O ∪ A_f)ᶜ ((O ∪ A_f) ∪ A_g)ᶜ
      hAf_erase (by rwa [hcc])

/-! ### Non-Vacuity Witnesses: Masked XOR and 2-Domain Refresh Gadgets -/

/-- Domain-wise masked XOR gadget on `t` share domains: `(a_j, b_j) ↦ a_j ⊕ b_j`. -/
def maskedXorFun (t : ℕ) (x : BitString (t * 2)) : BitString (t * 1 + 0) :=
  fun i ↦
    let d : Fin t := (finProdFinEquiv.symm (Fin.cast (Nat.add_zero (t * 1)) i)).1
    x (finProdFinEquiv (d, 0)) ^^ x (finProdFinEquiv (d, 1))

/-- Domain-wise masked XOR as a `DomainGadget t 2 1 0`. -/
noncomputable def maskedXorGadget (t : ℕ) : DomainGadget t 2 1 0 where
  hom := FinProbVectR.ofFun (maskedXorFun t)

/-- `maskedXorGadget t` is domain-isolating PINI (hence also erase-propagation PINI) for
every share count `t`. -/
theorem isStrongPINI_maskedXorGadget (t : ℕ) : IsStrongPINI (maskedXorGadget t) := by
  intro O P
  refine ⟨∅, by simp, ?_⟩
  rw [ReceivesEraseOn, Finset.union_empty, compl_compl, simulatableOn_iff_kernel_eq]
  intro x x' hagree
  simp only [maskedXorGadget, FinProbVectR.comp_toKernel, FinProbVectR.ofFun_toKernel,
    eraseMask_toKernel, PMF.pure_bind]
  congr 1
  rw [subBitProj_eq_iff]
  intro w hw
  have hw0 : w = Fin.castAdd 0 (Fin.cast (Nat.add_zero (t * 1)) w) := by ext; simp
  have hmem : Fin.cast (Nat.add_zero (t * 1)) w ∈ domainInputWires t 1 O := by
    rw [hw0] at hw
    exact (castAdd_mem_domainOutputProbeWires _).mp hw
  have hd : (finProdFinEquiv.symm (Fin.cast (Nat.add_zero (t * 1)) w)).1 ∈ O :=
    mem_domainInputWires.mp hmem
  simp only [maskedXorFun]
  rw [hagree _ ((finProdFinEquiv_mem_domainInputWires _ 0).mpr hd),
    hagree _ ((finProdFinEquiv_mem_domainInputWires _ 1).mpr hd)]

theorem isErasePINI_maskedXorGadget (t : ℕ) : IsErasePINI (maskedXorGadget t) :=
  (isStrongPINI_maskedXorGadget t).toIsErasePINI

/-- Randomized 2-domain refresh gadget with 1 random bit `r` exposed as an internal probe:
maps `(a₀, a₁; r)` to `(a₀ ⊕ r, a₁ ⊕ r, r)`. -/
def refresh2Fun (z : BitString (2 * 1 + 1)) : BitString (2 * 1 + 1) :=
  fun i ↦
    let a0 := z 0; let a1 := z 1; let r := z 2
    match i with
    | ⟨0, _⟩ => a0 ^^ r
    | ⟨1, _⟩ => a1 ^^ r
    | ⟨2, _⟩ => r

/-- 2-domain randomized refresh gadget as a `DomainGadget 2 1 1 1`. -/
noncomputable def refresh2Gadget : DomainGadget 2 1 1 1 where
  hom := FinProbVectR.ofCircuit 1 refresh2Fun

theorem refresh2Gadget_correct (z : BitString (2 * 1 + 1)) :
    (refresh2Fun z 0 ^^ refresh2Fun z 1) = (z 0 ^^ z 1) := by
  simp only [refresh2Fun]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> rfl

/-- `refresh2Gadget` is domain-isolating PINI (hence also erase-propagation PINI). -/
theorem isStrongPINI_refresh2Gadget : IsStrongPINI refresh2Gadget := by
  intro O P
  refine ⟨∅, by simp, ?_⟩
  rw [ReceivesEraseOn, Finset.union_empty, compl_compl, simulatableOn_iff_kernel_eq]
  intro x x' hagree
  simp only [refresh2Gadget, FinProbVectR.comp_toKernel, FinProbVectR.ofCircuit_toKernel,
    randomizedKernel_apply, eraseMask_toKernel, PMF.bind_map, Function.comp_def]
  change (uniformOfFintype (BitString 1)).map
      (fun r ↦ subBitProj (domainOutputProbeWires 2 1 1 O P) (refresh2Fun (bitAppend x r))) =
    (uniformOfFintype (BitString 1)).map
      (fun r ↦ subBitProj (domainOutputProbeWires 2 1 1 O P) (refresh2Fun (bitAppend x' r)))
  congr 1
  funext r
  rw [subBitProj_eq_iff]
  intro w hw
  have hbit : ∀ u : BitString 2,
      bitAppend u r 0 = u 0 ∧ bitAppend u r 1 = u 1 ∧ bitAppend u r 2 = r 0 := by
    intro u; refine ⟨?_, ?_, ?_⟩ <;> simp [bitAppend_apply]
  rcases hbit x with ⟨hx0, hx1, hr⟩
  rcases hbit x' with ⟨hx'0, hx'1, hr'⟩
  fin_cases w
  · have hmem : (0 : Fin 2) ∈ O := by
      have hw0 : (0 : Fin 3) ∈ domainOutputProbeWires 2 1 1 O P := hw
      have hw' : Fin.castAdd 1 (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = (0 : Fin 3) := by
        decide
      rw [← hw'] at hw0
      exact (finProdFinEquiv_mem_domainInputWires 0 0).mp
        ((castAdd_mem_domainOutputProbeWires _).mp hw0)
    have hx0eq : x 0 = x' 0 := by
      have h0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin 2) := by decide
      rw [← h0]
      exact hagree _ ((finProdFinEquiv_mem_domainInputWires 0 0).mpr hmem)
    simp only [refresh2Fun, hx0, hx'0, hr, hr', hx0eq]
  · have hmem : (1 : Fin 2) ∈ O := by
      have hw1 : (1 : Fin 3) ∈ domainOutputProbeWires 2 1 1 O P := hw
      have hw' : Fin.castAdd 1 (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = (1 : Fin 3) := by
        decide
      rw [← hw'] at hw1
      exact (finProdFinEquiv_mem_domainInputWires 1 0).mp
        ((castAdd_mem_domainOutputProbeWires _).mp hw1)
    have hx1eq : x 1 = x' 1 := by
      have h1 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = (1 : Fin 2) := by decide
      rw [← h1]
      exact hagree _ ((finProdFinEquiv_mem_domainInputWires 1 0).mpr hmem)
    simp only [refresh2Fun, hx1, hx'1, hr, hr', hx1eq]
  · simp only [refresh2Fun, hr, hr']

theorem isErasePINI_refresh2Gadget : IsErasePINI refresh2Gadget :=
  isStrongPINI_refresh2Gadget.toIsErasePINI

/-- Joint non-vacuity witness for `isErasePINI_comp` and `isStrongPINI_comp`:
the sequential composition of `refresh2Gadget` and `maskedXorGadget 2` is a nontrivial
randomized 2-domain gadget satisfying both `IsStrongPINI` and `IsErasePINI`. -/
theorem isErasePINI_refresh2_comp_maskedXor :
    IsErasePINI (refresh2Gadget.comp (maskedXorGadget 2)) :=
  isErasePINI_comp isErasePINI_refresh2Gadget (isErasePINI_maskedXorGadget 2)

/-! ### Counterexample: 2-Domain DOM Multiplication Is Not PINI (`main.tex:495-505`) -/

/-- Combinational circuit of 2-domain DOM multiplication (`main.tex:495-505`, `fig:cassiers`,
Cassiers–Standaert 2020):
- Domain 0 inputs: `a₀ = z 0`, `b₀ = z 1`.
- Domain 1 inputs: `a₁ = z 2`, `b₁ = z 3`.
- Fresh uniform random bit: `r = z 4`.
- Output shares (`Fin 2`): `c₀ = (a₀ ∧ b₀) ⊕ ((a₀ ∧ b₁) ⊕ r)`,
  `c₁ = (a₁ ∧ b₁) ⊕ ((a₁ ∧ b₀) ⊕ r)`.
- Internal partial-product probes (`Fin 4`): `(a₀ ∧ b₀, a₀ ∧ b₁, a₁ ∧ b₀, a₁ ∧ b₁)`. -/
def domMulFun (z : BitString (2 * 2 + 1)) : BitString (2 * 1 + 4) :=
  fun i ↦
    let a0 := z 0; let b0 := z 1
    let a1 := z 2; let b1 := z 3
    let r := z 4
    match i with
    | ⟨0, _⟩ => (a0 && b0) ^^ ((a0 && b1) ^^ r)
    | ⟨1, _⟩ => (a1 && b1) ^^ ((a1 && b0) ^^ r)
    | ⟨2, _⟩ => a0 && b0
    | ⟨3, _⟩ => a0 && b1
    | ⟨4, _⟩ => a1 && b0
    | ⟨5, _⟩ => a1 && b1

/-- 2-domain DOM multiplication as a `DomainGadget 2 2 1 4` (`main.tex:495-505`). -/
noncomputable def domMulGadget : DomainGadget 2 2 1 4 where
  hom := FinProbVectR.ofCircuit 1 domMulFun

/-- Correctness of 2-domain DOM multiplication: `c₀ ⊕ c₁ = (a₀ ⊕ a₁) ∧ (b₀ ⊕ b₁)`. -/
theorem domMulGadget_correct (z : BitString (2 * 2 + 1)) :
    (domMulFun z 0 ^^ domMulFun z 1) = ((z 0 ^^ z 2) && (z 1 ^^ z 3)) := by
  simp only [domMulFun]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> cases z 4 <;> rfl

/-- **DOM multiplication is NOT erase-propagation PINI** (`main.tex:495-505`, `fig:cassiers`):
with `O = ∅` (`o_q = 0`) and the single internal probe `P = {1}` (`p = a₀ ∧ b₁`, `p_q = 1`),
`p_q + o_q = 1 < 2`, yet `p` depends on BOTH domain `0` (`a₀`) and domain `1` (`b₁`), so
no input domain can receive an erase morphism. -/
theorem not_isErasePINI_domMulGadget : ¬ IsErasePINI domMulGadget := by
  intro hpini
  have hlt : ({(1 : Fin 4)} : Finset (Fin 4)).card + (∅ : Finset (Fin 2)).card < 2 := by
    decide
  rcases hpini ∅ {1} hlt with ⟨E, hEcard, herase⟩
  rw [ReceivesEraseOn, simulatableOn_iff_kernel_eq] at herase
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  rcases hEne with ⟨d, hd⟩
  let S := domainOutputProbeWires 2 1 4 ∅ {1}
  have hScard : S.card = 1 := by decide
  let idx0 : Fin S.card := ⟨0, by omega⟩
  have hSemb : S.orderEmbOfFin rfl idx0 = (3 : Fin 6) := by
    have hm : S.orderEmbOfFin rfl idx0 ∈ S := Finset.orderEmbOfFin_mem S rfl idx0
    have hSeq : S = {3} := by
      ext w
      fin_cases w <;> decide
    have hm' : S.orderEmbOfFin rfl idx0 ∈ ({3} : Finset (Fin 6)) := hSeq ▸ hm
    exact Finset.mem_singleton.mp hm'
  have hprobe_eval : ∀ x : BitString 4,
      ((domMulGadget.hom ≫ eraseMask S).toKernel x).map (fun y ↦ y idx0) =
        PMF.pure (x 0 && x 3) := by
    intro x
    simp only [domMulGadget, FinProbVectR.comp_toKernel, FinProbVectR.ofCircuit_toKernel,
      randomizedKernel_apply, eraseMask_toKernel, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    have hconst : (fun r : BitString 1 ↦
        PMF.pure (subBitProj S (domMulFun (bitAppend x r)) idx0)) =
        fun _ ↦ PMF.pure (x 0 && x 3) := by
      funext r
      congr 1
      simp only [subBitProj_apply, hSemb, domMulFun]
      simp [bitAppend_apply]
    rw [hconst, PMF.bind_const]
  fin_cases d
  · -- Domain 0 ∈ E: vary a₀ = x 0 while keeping domain 1 (a₁, b₁) = (false, true) fixed.
    let x : BitString 4 := fun i ↦ match i with | ⟨3, _⟩ => true | _ => false
    let x' : BitString 4 := fun i ↦ match i with | ⟨0, _⟩ => true | ⟨3, _⟩ => true | _ => false
    have hagree : ∀ w ∈ domainInputWires 2 2 Eᶜ, x w = x' w := by
      intro w hw
      have hdom : (finProdFinEquiv.symm w).1 ∈ Eᶜ := mem_domainInputWires.mp hw
      have hne0 : (finProdFinEquiv.symm w).1 ≠ 0 := fun h0 ↦
        (Finset.mem_compl.mp hdom) (h0 ▸ hd)
      fin_cases w
      · exfalso; exact hne0 (by decide)
      · rfl
      · rfl
      · rfl
    have hkern := herase x x' hagree
    have hmap := congrArg (fun p ↦ (p.map fun y ↦ y idx0) false) hkern
    rw [hprobe_eval x, hprobe_eval x'] at hmap
    have hx : (x 0 && x 3) = false := by decide
    have hx' : (x' 0 && x' 3) = true := by decide
    rw [hx, hx', PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide)] at hmap
    exact one_ne_zero hmap
  · -- Domain 1 ∈ E: vary b₁ = x 3 while keeping domain 0 (a₀, b₀) = (true, false) fixed.
    let x : BitString 4 := fun i ↦ match i with | ⟨0, _⟩ => true | _ => false
    let x' : BitString 4 := fun i ↦ match i with | ⟨0, _⟩ => true | ⟨3, _⟩ => true | _ => false
    have hagree : ∀ w ∈ domainInputWires 2 2 Eᶜ, x w = x' w := by
      intro w hw
      have hdom : (finProdFinEquiv.symm w).1 ∈ Eᶜ := mem_domainInputWires.mp hw
      have hne1 : (finProdFinEquiv.symm w).1 ≠ 1 := fun h1 ↦
        (Finset.mem_compl.mp hdom) (h1 ▸ hd)
      fin_cases w
      · rfl
      · rfl
      · rfl
      · exfalso; exact hne1 (by decide)
    have hkern := herase x x' hagree
    have hmap := congrArg (fun p ↦ (p.map fun y ↦ y idx0) false) hkern
    rw [hprobe_eval x, hprobe_eval x'] at hmap
    have hx : (x 0 && x 3) = false := by decide
    have hx' : (x' 0 && x' 3) = true := by decide
    rw [hx, hx', PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide)] at hmap
    exact one_ne_zero hmap

/-- **DOM multiplication is also NOT domain-isolating PINI** (`main.tex:495-505`). -/
theorem not_isStrongPINI_domMulGadget : ¬ IsStrongPINI domMulGadget :=
  fun h ↦ not_isErasePINI_domMulGadget h.toIsErasePINI

end Papers.arxiv_2303_00580
