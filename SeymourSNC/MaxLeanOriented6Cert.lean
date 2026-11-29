/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.MaxLeanOriented6
public import SeymourSNC.MaxLeanOriented6Part0
public import SeymourSNC.MaxLeanOriented6Part1
public import SeymourSNC.MaxLeanOriented6Part2
public import SeymourSNC.MaxLeanOriented6Part3
public import SeymourSNC.MaxLeanOriented6Part4
public import SeymourSNC.MaxLeanOriented6Part5
public import SeymourSNC.MaxLeanOriented6Part6
public import SeymourSNC.MaxLeanOriented6Part7

import Mathlib.Tactic

/-!
# Max Lean Hardening (Part 3b): Complete $k \le 6$ Oriented-Graph Blowup Classification (`thm:oriented6`)

Pure-kernel certificates and final classification theorems for **Theorem `thm:oriented6`** of
`papers/seymour-second-neighborhood/draft1` (all oriented graphs on $1 \le |V| \le 6$ vertices):

- **Orders $k \in \{1, 2, 3, 4, 5\}$ (`oriented_le_five_blowup_has_strong`):**
  Every oriented graph $Q$ on $1 \le |V| \le 5$ vertices and every positive weight vector
  $\mathbf{n} : V \to \mathbb{N}_{\ge 1}$ admits a strong Seymour vertex in BOTH
  `emptyBlowup Q n` and `ttBlowup Q n`.
- **Order $k = 6$ (`oriented_six_blowup_no_strong_iff`):**
  An oriented graph $Q$ on $6$ vertices admits a positive weight vector $\mathbf{n}$ for which
  `emptyBlowup Q n` (equivalently `ttBlowup Q n`) has no strong Seymour vertex if and only if
  $Q \cong \mathrm{DzitsoevQ}$ ($Q_{15}$) or $Q \cong \mathrm{delOneArc}\;\mathrm{DzitsoevQ}\;0\;5$ ($Q_{14}$).
- **Combined Theorem `thm:oriented6` (`thm_oriented6_classification`):**
  For EVERY finite oriented graph $Q$ with $1 \le |V| \le 6$, $Q$ has a positive weight vector
  whose empty-fiber (or transitive-tournament) blowup lacks a strong Seymour vertex if and only if
  $Q \cong Q_{15}$ or $Q \cong Q_{14}$.

Zero `sorry`, zero `native_decide`, standard 3 Lean axioms only.
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Order $k = 4$ and $k = 5$ Pure-Kernel Impossibility Certificates -/

private def dataK4 : List Nat :=
[
  12565257738780946, 14397547183223672, 10984173960696702, 23705016258276479, 166362210643024
]

private theorem certK4_ok :
    (checkCert6 4 15 (State6.initK 4) ⟨0, 0, dataK4⟩).isSome = true :=
  rfl

/-- Helper: permute `(Q, n)` on `Fin k` so weights become antitone while preserving `HasNoProperOutClosed`
and `HasBlowupHallViolation`. -/
private theorem permute_to_antitone {k : ℕ} (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (hno : HasNoProperOutClosed Q) (n : Fin k → ℕ)
    (hV : ∀ i, HasBlowupHallViolation Q n i) :
    ∃ (Q' : OrientedGraph (Fin k)) (_ : DecidableRel Q'.adj) (_ : Q.Iso Q') (n' : Fin k → ℕ),
      HasNoProperOutClosed Q' ∧ Antitone n' ∧ (∀ i, HasBlowupHallViolation Q' n' i) := by
  obtain ⟨σ, hanti⟩ := exists_perm_antitone n
  let Q' := pullbackGraph σ.symm Q
  let e : Q.Iso Q' := pullbackGraphIso σ.symm Q
  let n' : Fin k → ℕ := fun i => n (σ i)
  refine ⟨Q', inferInstance, e, n', hasNoProperOutClosed_of_iso e hno, hanti, ?_⟩
  intro i
  have hv := (blowup_hallViolation_iso_iff e n (σ i)).mp (hV (σ i))
  simpa [e, pullbackGraphIso, n'] using hv

/-- No 4-vertex oriented graph admits positive weights with blowup Hall violations at every vertex. -/
theorem oriented_k4_imposs (Q : OrientedGraph (Fin 4)) [DecidableRel Q.adj]
    (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i) : ¬ ∀ i, HasBlowupHallViolation Q n i := by
  intro hV
  by_cases hno : HasNoProperOutClosed Q
  · obtain ⟨Q', _, _, n', hno', hanti, hV'⟩ := permute_to_antitone Q hno n hV
    obtain ⟨hk, _⟩ := checkCert6_sound (by omega) (by omega) Q' hno' n' hanti hV'
      15 (State6.initK 4) ⟨0, 0, dataK4⟩ (stateMatches6_initK (by omega) Q') certK4_ok
    omega
  · unfold HasNoProperOutClosed at hno
    push Not at hno
    rcases hno with ⟨C, hCne, hClt, hCcl⟩
    simp only [Fintype.card_fin] at hClt
    obtain ⟨m, hm1, hmlt, Q', _, n', hn', hV'⟩ :=
      exists_smaller_of_proper_outClosed Q C hCne hClt hCcl n hn hV
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl | rfl
    · exact oriented_k1_imposs Q' n' hV'
    · exact oriented_k2_imposs Q' n' hV'
    · exact oriented_k3_imposs Q' n' hn' hV'

private def dataK5 : List Nat :=
[
  2546503709168152, 7457083791781028, 46342259189615624, 14536248250244439, 44204800163421566, 2546503633874590,
  37212548597589002, 2546540551997597, 46734808807941130, 3468427493090826, 48214126909826057, 44204850124294159,
  44372595793530014, 14539555397306640, 44213618781407870, 46342259172225866, 44500699537775964, 7058933690375771,
  14685758038674438, 3832344138353796, 15626484809899526, 23226283854728200, 13965443299937300, 14527898815267886,
  7182234239118975, 860973473075984, 11151969749640876, 44767810271718527, 37212114266660621, 3661399815259194,
  32142543754625807, 35803588247125811, 16466480243608596, 2426648369501060, 2397135051136268, 21003547556906508,
  34101052538951174, 7401380481480606, 11161710241841420, 50385174100062591, 51230713605619495, 14782033808162599,
  6205730761674116, 47940603955774216, 37219036416194717, 1709805309139481, 37480694399372546, 2542075387982636,
  37480694296358052, 35522464089638413, 35516029597715537, 5361760621135144, 5715946357169158, 569629913084465,
  13917857026019085, 35803588739412850, 47309825108937746, 37480694296358060, 13931008215093005, 41181351142194733,
  43924398709871131, 1711519444576414, 21572487008225440, 14768831396882433, 2534425984118149, 11391132333024272,
  44644626074345093, 12560846942338605, 33825720727209268, 3386760041352760, 25464880957166089, 5096350299073950,
  2332751676874765, 50193507726656521, 45049274134928797, 15888181160383566, 17880508058736462, 147
]

private theorem certK5_ok :
    (checkCert6 5 22 (State6.initK 5) ⟨0, 0, dataK5⟩).isSome = true :=
  rfl

/-- No 5-vertex oriented graph admits positive weights with blowup Hall violations at every vertex. -/
theorem oriented_k5_imposs (Q : OrientedGraph (Fin 5)) [DecidableRel Q.adj]
    (n : Fin 5 → ℕ) (hn : ∀ i, 1 ≤ n i) : ¬ ∀ i, HasBlowupHallViolation Q n i := by
  intro hV
  by_cases hno : HasNoProperOutClosed Q
  · obtain ⟨Q', _, _, n', hno', hanti, hV'⟩ := permute_to_antitone Q hno n hV
    obtain ⟨hk, _⟩ := checkCert6_sound (by omega) (by omega) Q' hno' n' hanti hV'
      22 (State6.initK 5) ⟨0, 0, dataK5⟩ (stateMatches6_initK (by omega) Q') certK5_ok
    omega
  · unfold HasNoProperOutClosed at hno
    push Not at hno
    rcases hno with ⟨C, hCne, hClt, hCcl⟩
    simp only [Fintype.card_fin] at hClt
    obtain ⟨m, hm1, hmlt, Q', _, n', hn', hV'⟩ :=
      exists_smaller_of_proper_outClosed Q C hCne hClt hCcl n hn hV
    have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm with rfl | rfl | rfl | rfl
    · exact oriented_k1_imposs Q' n' hV'
    · exact oriented_k2_imposs Q' n' hV'
    · exact oriented_k3_imposs Q' n' hn' hV'
    · exact oriented_k4_imposs Q' n' hn' hV'

/-! ## Section 2: Order $k = 6$ Dispatch Tree Combining All 38 Sharded Certificates -/

private theorem oriented_k6_sorted_no_outClosed_iso (Q : OrientedGraph (Fin 6))
    [DecidableRel Q.adj] (hno : HasNoProperOutClosed Q)
    (n : Fin 6 → ℕ) (hanti : Antitone n) (hV : ∀ i, HasBlowupHallViolation Q n i) :
    Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)) := by
  have hm0 : StateMatches6 6 Q (State6.initK 6) := stateMatches6_initK (by omega) Q

  by_cases h_0 : Q.adj (5 : Fin 6) (0 : Fin 6)
  · have hmL0 := stateMatches6_addArc (by omega) hm0 h_0
    by_cases h_1 : Q.adj (4 : Fin 6) (0 : Fin 6)
    · have hmL1 := stateMatches6_addArc (by omega) hmL0 h_1
      by_cases h_2 : Q.adj (5 : Fin 6) (1 : Fin 6)
      · have hmL2 := stateMatches6_addArc (by omega) hmL1 h_2
        by_cases h_3 : Q.adj (5 : Fin 6) (2 : Fin 6)
        · have hmL3 := stateMatches6_addArc (by omega) hmL2 h_3
          change StateMatches6 6 Q st6_00 at hmL3
          obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_00 ⟨0, 0, data6_00⟩ hmL3 cert6_00_ok
          exact hiso
        · have hmR3 := stateMatches6_delArc hmL2 h_3
          by_cases h_4 : Q.adj (5 : Fin 6) (3 : Fin 6)
          · have hmL4 := stateMatches6_addArc (by omega) hmR3 h_4
            change StateMatches6 6 Q st6_01 at hmL4
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_01 ⟨0, 0, data6_01⟩ hmL4 cert6_01_ok
            exact hiso
          · have hmR4 := stateMatches6_delArc hmR3 h_4
            change StateMatches6 6 Q st6_02 at hmR4
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_02 ⟨0, 0, data6_02⟩ hmR4 cert6_02_ok
            exact hiso
      · have hmR2 := stateMatches6_delArc hmL1 h_2
        by_cases h_5 : Q.adj (5 : Fin 6) (2 : Fin 6)
        · have hmL5 := stateMatches6_addArc (by omega) hmR2 h_5
          by_cases h_6 : Q.adj (5 : Fin 6) (3 : Fin 6)
          · have hmL6 := stateMatches6_addArc (by omega) hmL5 h_6
            by_cases h_7 : Q.adj (4 : Fin 6) (5 : Fin 6)
            · have hmL7 := stateMatches6_addArc (by omega) hmL6 h_7
              change StateMatches6 6 Q st6_03 at hmL7
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_03 ⟨0, 0, data6_03⟩ hmL7 cert6_03_ok
              exact hiso
            · have hmR7 := stateMatches6_delArc hmL6 h_7
              change StateMatches6 6 Q st6_04 at hmR7
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_04 ⟨0, 0, data6_04⟩ hmR7 cert6_04_ok
              exact hiso
          · have hmR6 := stateMatches6_delArc hmL5 h_6
            by_cases h_8 : Q.adj (5 : Fin 6) (4 : Fin 6)
            · have hmL8 := stateMatches6_addArc (by omega) hmR6 h_8
              change StateMatches6 6 Q st6_05 at hmL8
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_05 ⟨0, 0, data6_05⟩ hmL8 cert6_05_ok
              exact hiso
            · have hmR8 := stateMatches6_delArc hmR6 h_8
              by_cases h_9 : Q.adj (4 : Fin 6) (1 : Fin 6)
              · have hmL9 := stateMatches6_addArc (by omega) hmR8 h_9
                change StateMatches6 6 Q st6_06 at hmL9
                obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_06 ⟨0, 0, data6_06⟩ hmL9 cert6_06_ok
                exact hiso
              · have hmR9 := stateMatches6_delArc hmR8 h_9
                by_cases h_10 : Q.adj (4 : Fin 6) (2 : Fin 6)
                · have hmL10 := stateMatches6_addArc (by omega) hmR9 h_10
                  change StateMatches6 6 Q st6_07 at hmL10
                  obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_07 ⟨0, 0, data6_07⟩ hmL10 cert6_07_ok
                  exact hiso
                · have hmR10 := stateMatches6_delArc hmR9 h_10
                  change StateMatches6 6 Q st6_08 at hmR10
                  obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_08 ⟨0, 0, data6_08⟩ hmR10 cert6_08_ok
                  exact hiso
        · have hmR5 := stateMatches6_delArc hmR2 h_5
          by_cases h_11 : Q.adj (5 : Fin 6) (3 : Fin 6)
          · have hmL11 := stateMatches6_addArc (by omega) hmR5 h_11
            by_cases h_12 : Q.adj (5 : Fin 6) (4 : Fin 6)
            · have hmL12 := stateMatches6_addArc (by omega) hmL11 h_12
              change StateMatches6 6 Q st6_09 at hmL12
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_09 ⟨0, 0, data6_09⟩ hmL12 cert6_09_ok
              exact hiso
            · have hmR12 := stateMatches6_delArc hmL11 h_12
              by_cases h_13 : Q.adj (4 : Fin 6) (1 : Fin 6)
              · have hmL13 := stateMatches6_addArc (by omega) hmR12 h_13
                change StateMatches6 6 Q st6_10 at hmL13
                obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_10 ⟨0, 0, data6_10⟩ hmL13 cert6_10_ok
                exact hiso
              · have hmR13 := stateMatches6_delArc hmR12 h_13
                by_cases h_14 : Q.adj (4 : Fin 6) (2 : Fin 6)
                · have hmL14 := stateMatches6_addArc (by omega) hmR13 h_14
                  change StateMatches6 6 Q st6_11 at hmL14
                  obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_11 ⟨0, 0, data6_11⟩ hmL14 cert6_11_ok
                  exact hiso
                · have hmR14 := stateMatches6_delArc hmR13 h_14
                  change StateMatches6 6 Q st6_12 at hmR14
                  obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_12 ⟨0, 0, data6_12⟩ hmR14 cert6_12_ok
                  exact hiso
          · have hmR11 := stateMatches6_delArc hmR5 h_11
            by_cases h_15 : Q.adj (4 : Fin 6) (1 : Fin 6)
            · have hmL15 := stateMatches6_addArc (by omega) hmR11 h_15
              change StateMatches6 6 Q st6_13 at hmL15
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_13 ⟨0, 0, data6_13⟩ hmL15 cert6_13_ok
              exact hiso
            · have hmR15 := stateMatches6_delArc hmR11 h_15
              by_cases h_16 : Q.adj (4 : Fin 6) (2 : Fin 6)
              · have hmL16 := stateMatches6_addArc (by omega) hmR15 h_16
                change StateMatches6 6 Q st6_14 at hmL16
                obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_14 ⟨0, 0, data6_14⟩ hmL16 cert6_14_ok
                exact hiso
              · have hmR16 := stateMatches6_delArc hmR15 h_16
                by_cases h_17 : Q.adj (4 : Fin 6) (3 : Fin 6)
                · have hmL17 := stateMatches6_addArc (by omega) hmR16 h_17
                  change StateMatches6 6 Q st6_15 at hmL17
                  obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_15 ⟨0, 0, data6_15⟩ hmL17 cert6_15_ok
                  exact hiso
                · have hmR17 := stateMatches6_delArc hmR16 h_17
                  by_cases h_18 : Q.adj (5 : Fin 6) (4 : Fin 6)
                  · have hmL18 := stateMatches6_addArc (by omega) hmR17 h_18
                    change StateMatches6 6 Q st6_16 at hmL18
                    obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_16 ⟨0, 0, data6_16⟩ hmL18 cert6_16_ok
                    exact hiso
                  · have hmR18 := stateMatches6_delArc hmR17 h_18
                    change StateMatches6 6 Q st6_17 at hmR18
                    obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_17 ⟨0, 0, data6_17⟩ hmR18 cert6_17_ok
                    exact hiso
    · have hmR1 := stateMatches6_delArc hmL0 h_1
      by_cases h_19 : Q.adj (5 : Fin 6) (4 : Fin 6)
      · have hmL19 := stateMatches6_addArc (by omega) hmR1 h_19
        by_cases h_20 : Q.adj (4 : Fin 6) (1 : Fin 6)
        · have hmL20 := stateMatches6_addArc (by omega) hmL19 h_20
          by_cases h_21 : Q.adj (4 : Fin 6) (2 : Fin 6)
          · have hmL21 := stateMatches6_addArc (by omega) hmL20 h_21
            change StateMatches6 6 Q st6_18 at hmL21
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_18 ⟨0, 0, data6_18⟩ hmL21 cert6_18_ok
            exact hiso
          · have hmR21 := stateMatches6_delArc hmL20 h_21
            change StateMatches6 6 Q st6_19 at hmR21
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_19 ⟨0, 0, data6_19⟩ hmR21 cert6_19_ok
            exact hiso
        · have hmR20 := stateMatches6_delArc hmL19 h_20
          change StateMatches6 6 Q st6_20 at hmR20
          obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_20 ⟨0, 0, data6_20⟩ hmR20 cert6_20_ok
          exact hiso
      · have hmR19 := stateMatches6_delArc hmR1 h_19
        by_cases h_22 : Q.adj (5 : Fin 6) (1 : Fin 6)
        · have hmL22 := stateMatches6_addArc (by omega) hmR19 h_22
          change StateMatches6 6 Q st6_21 at hmL22
          obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_21 ⟨0, 0, data6_21⟩ hmL22 cert6_21_ok
          exact hiso
        · have hmR22 := stateMatches6_delArc hmR19 h_22
          by_cases h_23 : Q.adj (5 : Fin 6) (2 : Fin 6)
          · have hmL23 := stateMatches6_addArc (by omega) hmR22 h_23
            change StateMatches6 6 Q st6_22 at hmL23
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_22 ⟨0, 0, data6_22⟩ hmL23 cert6_22_ok
            exact hiso
          · have hmR23 := stateMatches6_delArc hmR22 h_23
            by_cases h_24 : Q.adj (4 : Fin 6) (1 : Fin 6)
            · have hmL24 := stateMatches6_addArc (by omega) hmR23 h_24
              change StateMatches6 6 Q st6_23 at hmL24
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_23 ⟨0, 0, data6_23⟩ hmL24 cert6_23_ok
              exact hiso
            · have hmR24 := stateMatches6_delArc hmR23 h_24
              change StateMatches6 6 Q st6_24 at hmR24
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_24 ⟨0, 0, data6_24⟩ hmR24 cert6_24_ok
              exact hiso
  · have hmR0 := stateMatches6_delArc hm0 h_0
    by_cases h_25 : Q.adj (5 : Fin 6) (1 : Fin 6)
    · have hmL25 := stateMatches6_addArc (by omega) hmR0 h_25
      by_cases h_26 : Q.adj (5 : Fin 6) (2 : Fin 6)
      · have hmL26 := stateMatches6_addArc (by omega) hmL25 h_26
        by_cases h_27 : Q.adj (5 : Fin 6) (3 : Fin 6)
        · have hmL27 := stateMatches6_addArc (by omega) hmL26 h_27
          by_cases h_28 : Q.adj (4 : Fin 6) (5 : Fin 6)
          · have hmL28 := stateMatches6_addArc (by omega) hmL27 h_28
            change StateMatches6 6 Q st6_25 at hmL28
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_25 ⟨0, 0, data6_25⟩ hmL28 cert6_25_ok
            exact hiso
          · have hmR28 := stateMatches6_delArc hmL27 h_28
            change StateMatches6 6 Q st6_26 at hmR28
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_26 ⟨0, 0, data6_26⟩ hmR28 cert6_26_ok
            exact hiso
        · have hmR27 := stateMatches6_delArc hmL26 h_27
          by_cases h_29 : Q.adj (5 : Fin 6) (4 : Fin 6)
          · have hmL29 := stateMatches6_addArc (by omega) hmR27 h_29
            change StateMatches6 6 Q st6_27 at hmL29
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_27 ⟨0, 0, data6_27⟩ hmL29 cert6_27_ok
            exact hiso
          · have hmR29 := stateMatches6_delArc hmR27 h_29
            by_cases h_30 : Q.adj (4 : Fin 6) (0 : Fin 6)
            · have hmL30 := stateMatches6_addArc (by omega) hmR29 h_30
              change StateMatches6 6 Q st6_28 at hmL30
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_28 ⟨0, 0, data6_28⟩ hmL30 cert6_28_ok
              exact hiso
            · have hmR30 := stateMatches6_delArc hmR29 h_30
              change StateMatches6 6 Q st6_29 at hmR30
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_29 ⟨0, 0, data6_29⟩ hmR30 cert6_29_ok
              exact hiso
      · have hmR26 := stateMatches6_delArc hmL25 h_26
        by_cases h_31 : Q.adj (5 : Fin 6) (3 : Fin 6)
        · have hmL31 := stateMatches6_addArc (by omega) hmR26 h_31
          by_cases h_32 : Q.adj (5 : Fin 6) (4 : Fin 6)
          · have hmL32 := stateMatches6_addArc (by omega) hmL31 h_32
            change StateMatches6 6 Q st6_30 at hmL32
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_30 ⟨0, 0, data6_30⟩ hmL32 cert6_30_ok
            exact hiso
          · have hmR32 := stateMatches6_delArc hmL31 h_32
            change StateMatches6 6 Q st6_31 at hmR32
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_31 ⟨0, 0, data6_31⟩ hmR32 cert6_31_ok
            exact hiso
        · have hmR31 := stateMatches6_delArc hmR26 h_31
          change StateMatches6 6 Q st6_32 at hmR31
          obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_32 ⟨0, 0, data6_32⟩ hmR31 cert6_32_ok
          exact hiso
    · have hmR25 := stateMatches6_delArc hmR0 h_25
      by_cases h_33 : Q.adj (5 : Fin 6) (2 : Fin 6)
      · have hmL33 := stateMatches6_addArc (by omega) hmR25 h_33
        by_cases h_34 : Q.adj (5 : Fin 6) (3 : Fin 6)
        · have hmL34 := stateMatches6_addArc (by omega) hmL33 h_34
          by_cases h_35 : Q.adj (5 : Fin 6) (4 : Fin 6)
          · have hmL35 := stateMatches6_addArc (by omega) hmL34 h_35
            by_cases h_36 : Q.adj (4 : Fin 6) (0 : Fin 6)
            · have hmL36 := stateMatches6_addArc (by omega) hmL35 h_36
              change StateMatches6 6 Q st6_33 at hmL36
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_33 ⟨0, 0, data6_33⟩ hmL36 cert6_33_ok
              exact hiso
            · have hmR36 := stateMatches6_delArc hmL35 h_36
              change StateMatches6 6 Q st6_34 at hmR36
              obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_34 ⟨0, 0, data6_34⟩ hmR36 cert6_34_ok
              exact hiso
          · have hmR35 := stateMatches6_delArc hmL34 h_35
            change StateMatches6 6 Q st6_35 at hmR35
            obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_35 ⟨0, 0, data6_35⟩ hmR35 cert6_35_ok
            exact hiso
        · have hmR34 := stateMatches6_delArc hmL33 h_34
          change StateMatches6 6 Q st6_36 at hmR34
          obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_36 ⟨0, 0, data6_36⟩ hmR34 cert6_36_ok
          exact hiso
      · have hmR33 := stateMatches6_delArc hmR25 h_33
        change StateMatches6 6 Q st6_37 at hmR33
        obtain ⟨_, hiso⟩ := checkCert6_sound (by omega) (by omega) Q hno n hanti hV 28 st6_37 ⟨0, 0, data6_37⟩ hmR33 cert6_37_ok
        exact hiso


/-- Every 6-vertex oriented graph admitting positive weights with Hall violations at every vertex
is isomorphic to `DzitsoevQ` ($Q_{15}$) or `delOneArc DzitsoevQ 0 5` ($Q_{14}$). -/
theorem oriented_k6_hallViolation_iso (Q : OrientedGraph (Fin 6)) [DecidableRel Q.adj]
    (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i) (hV : ∀ i, HasBlowupHallViolation Q n i) :
    Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)) := by
  by_cases hno : HasNoProperOutClosed Q
  · obtain ⟨Q', _, e, n', hno', hanti, hV'⟩ := permute_to_antitone Q hno n hV
    rcases oriented_k6_sorted_no_outClosed_iso Q' hno' n' hanti hV' with h15 | h14
    · exact h15.elim fun e15 => Or.inl ⟨⟨e.toEquiv.trans e15.toEquiv, fun u v =>
        (e.map_adj' u v).trans (e15.map_adj' (e.toEquiv u) (e.toEquiv v))⟩⟩
    · exact h14.elim fun e14 => Or.inr ⟨⟨e.toEquiv.trans e14.toEquiv, fun u v =>
        (e.map_adj' u v).trans (e14.map_adj' (e.toEquiv u) (e.toEquiv v))⟩⟩
  · exfalso
    unfold HasNoProperOutClosed at hno
    push Not at hno
    rcases hno with ⟨C, hCne, hClt, hCcl⟩
    simp only [Fintype.card_fin] at hClt
    obtain ⟨m, hm1, hmlt, Q', _, n', hn', hV'⟩ :=
      exists_smaller_of_proper_outClosed Q C hCne hClt hCcl n hn hV
    have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact oriented_k1_imposs Q' n' hV'
    · exact oriented_k2_imposs Q' n' hV'
    · exact oriented_k3_imposs Q' n' hn' hV'
    · exact oriented_k4_imposs Q' n' hn' hV'
    · exact oriented_k5_imposs Q' n' hn' hV'

/-! ## Section 3: Final Public Theorems for `thm:oriented6` (Arbitrary Finite Vertex Types) -/

/-- **Theorem `thm:oriented6` (Part 1, $1 \le |V| \le 5$):**
Every oriented graph $Q$ on $1 \le |V| \le 5$ vertices and every positive weight vector
$\mathbf{n} : V \to \mathbb{N}_{\ge 1}$ has a strong Seymour vertex in BOTH
`emptyBlowup Q n` and `ttBlowup Q n`. -/
theorem oriented_le_five_blowup_has_strong {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj]
    (h1 : 1 ≤ Fintype.card V) (h5 : Fintype.card V ≤ 5)
    (n : V → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧
    (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  have hex : ∃ i : V, ¬ HasBlowupHallViolation Q n i := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
        Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
    have aux : ∀ (k : ℕ), Fintype.card V = k →
        (∀ (Q' : OrientedGraph (Fin k)) [DecidableRel Q'.adj] (n' : Fin k → ℕ),
          (∀ j, 1 ≤ n' j) → (∀ j, HasBlowupHallViolation Q' n' j) → False) → False := by
      intro k hk hcontra
      let e : V ≃ Fin k := Fintype.equivFinOfCardEq hk
      let Q' := pullbackGraph e Q
      let n' : Fin k → ℕ := fun j => n (e.symm j)
      refine hcontra Q' n' (fun j => hn (e.symm j)) (fun j => ?_)
      have hv := (blowup_hallViolation_iso_iff (pullbackGraphIso e Q) n (e.symm j)).mp (hall (e.symm j))
      simpa [pullbackGraphIso, n'] using hv
    rcases hcard with h | h | h | h | h
    · exact aux 1 h (fun Q' _ n' _ hV' => oriented_k1_imposs Q' n' hV')
    · exact aux 2 h (fun Q' _ n' _ hV' => oriented_k2_imposs Q' n' hV')
    · exact aux 3 h (fun Q' _ n' hn' hV' => oriented_k3_imposs Q' n' hn' hV')
    · exact aux 4 h (fun Q' _ n' hn' hV' => oriented_k4_imposs Q' n' hn' hV')
    · exact aux 5 h (fun Q' _ n' hn' hV' => oriented_k5_imposs Q' n' hn' hV')
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr hex,
         (ttBlowup_exists_strong_iff Q n hn).mpr hex⟩

/-- Helper: transporting the explicit sharpness witnesses for `DzitsoevQ` and `delOneArc DzitsoevQ 0 5`
back along any graph isomorphism. -/
private theorem exists_no_strong_of_iso_q15_or_q14 {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj]
    (h : Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5))) :
    ∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧
      (¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧
      (¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  rcases h with h15 | h14
  · exact h15.elim fun e => by
      let n : V → ℕ := fun v => dzitsoev36Sizes (e.toEquiv v)
      have hn : ∀ v, 1 ≤ n v := fun v => by
        dsimp [n]; generalize e.toEquiv v = j; fin_cases j <;> decide
      have hnd : ∀ j : Fin 6, 1 ≤ dzitsoev36Sizes j := fun j => by fin_cases j <;> decide
      have hAllD : ∀ j : Fin 6, HasBlowupHallViolation DzitsoevQ dzitsoev36Sizes j := by
        have hno := dzitsoev_36_witness.2.2.2.1
        rw [emptyBlowup_exists_strong_iff DzitsoevQ dzitsoev36Sizes hnd] at hno
        push Not at hno
        exact hno
      have hAllQ : ∀ v : V, HasBlowupHallViolation Q n v := by
        intro v
        have hv := (blowup_hallViolation_iso_iff e n v).mpr
        apply hv
        have hfun : (fun j => n (e.toEquiv.symm j)) = dzitsoev36Sizes := by
          funext j; simp [n]
        rw [hfun]
        exact hAllD (e.toEquiv v)
      refine ⟨n, hn, ?_, ?_⟩
      · rw [emptyBlowup_exists_strong_iff Q n hn]; push Not; exact hAllQ
      · rw [ttBlowup_exists_strong_iff Q n hn]; push Not; exact hAllQ
  · exact h14.elim fun e => by
      let n : V → ℕ := fun v => dzitsoevDel05Sizes (e.toEquiv v)
      have hn : ∀ v, 1 ≤ n v := fun v => by
        dsimp [n]; generalize e.toEquiv v = j; fin_cases j <;> decide
      have hnd : ∀ j : Fin 6, 1 ≤ dzitsoevDel05Sizes j := fun j => by fin_cases j <;> decide
      have hAllD : ∀ j : Fin 6, HasBlowupHallViolation (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes j := by
        have hno := dzitsoev_del05_51_witness.2.2.1
        rw [emptyBlowup_exists_strong_iff (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes hnd] at hno
        push Not at hno
        exact hno
      have hAllQ : ∀ v : V, HasBlowupHallViolation Q n v := by
        intro v
        have hv := (blowup_hallViolation_iso_iff e n v).mpr
        apply hv
        have hfun : (fun j => n (e.toEquiv.symm j)) = dzitsoevDel05Sizes := by
          funext j; simp [n]
        rw [hfun]
        exact hAllD (e.toEquiv v)
      refine ⟨n, hn, ?_, ?_⟩
      · rw [emptyBlowup_exists_strong_iff Q n hn]; push Not; exact hAllQ
      · rw [ttBlowup_exists_strong_iff Q n hn]; push Not; exact hAllQ

/-- **Theorem `thm:oriented6` (Part 2, $|V| = 6$):**
A 6-vertex oriented graph $Q$ admits positive integer weights whose empty-fiber (equivalently,
transitive-tournament) blowup has no strong Seymour vertex if and only if
$Q \cong \mathrm{DzitsoevQ}$ ($Q_{15}$) or $Q \cong \mathrm{delOneArc}\;\mathrm{DzitsoevQ}\;0\;5$ ($Q_{14}$). -/
theorem oriented_six_blowup_no_strong_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj] (h6 : Fintype.card V = 6) :
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) ∧
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) := by
  have hfwd : ∀ (n : V → ℕ), (∀ i, 1 ≤ n i) → (∀ i, HasBlowupHallViolation Q n i) →
      Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)) := by
    intro n hn hAll
    let e : V ≃ Fin 6 := Fintype.equivFinOfCardEq h6
    let Q' := pullbackGraph e Q
    let eiso : Q.Iso Q' := pullbackGraphIso e Q
    let n' : Fin 6 → ℕ := fun j => n (e.symm j)
    have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.symm j)
    have hV' : ∀ j, HasBlowupHallViolation Q' n' j := by
      intro j
      have hv := (blowup_hallViolation_iso_iff eiso n (e.symm j)).mp (hAll (e.symm j))
      simpa [eiso, pullbackGraphIso, n'] using hv
    rcases oriented_k6_hallViolation_iso Q' n' hn' hV' with h15 | h14
    · exact h15.elim fun e15 => Or.inl ⟨⟨eiso.toEquiv.trans e15.toEquiv, fun u v =>
        (eiso.map_adj' u v).trans (e15.map_adj' (eiso.toEquiv u) (eiso.toEquiv v))⟩⟩
    · exact h14.elim fun e14 => Or.inr ⟨⟨eiso.toEquiv.trans e14.toEquiv, fun u v =>
        (eiso.map_adj' u v).trans (e14.map_adj' (eiso.toEquiv u) (eiso.toEquiv v))⟩⟩
  constructor
  · constructor
    · rintro ⟨n, hn, hno⟩
      rw [emptyBlowup_exists_strong_iff Q n hn] at hno
      push Not at hno
      exact hfwd n hn hno
    · intro hiso
      obtain ⟨n, hn, hnoE, _⟩ := exists_no_strong_of_iso_q15_or_q14 Q hiso
      exact ⟨n, hn, hnoE⟩
  · constructor
    · rintro ⟨n, hn, hno⟩
      rw [ttBlowup_exists_strong_iff Q n hn] at hno
      push Not at hno
      exact hfwd n hn hno
    · intro hiso
      obtain ⟨n, hn, _, hnoT⟩ := exists_no_strong_of_iso_q15_or_q14 Q hiso
      exact ⟨n, hn, hnoT⟩

/-- **Theorem `thm:oriented6` (Complete $1 \le |V| \le 6$ Oriented-Graph Blowup Classification):**
Let $Q$ be an oriented graph on $1$ to $6$ vertices. Then $Q$ has a vector $\mathbf{n}$ of
positive integers for which $Q[\mathbf{n}]$ (`emptyBlowup Q n`) has no strong Seymour vertex
exactly when $Q \cong Q_{15}$ (`DzitsoevQ`) or $Q \cong Q_{14}$ (`delOneArc DzitsoevQ 0 5`),
and the same holds with $Q[TT_{\mathbf{n}}]$ (`ttBlowup Q n`) in place of $Q[\mathbf{n}]$. -/
theorem thm_oriented6_classification {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj]
    (h1 : 1 ≤ Fintype.card V) (h6 : Fintype.card V ≤ 6) :
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) ∧
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) := by
  by_cases hcard6 : Fintype.card V = 6
  · exact oriented_six_blowup_no_strong_iff Q hcard6
  · have h5 : Fintype.card V ≤ 5 := by omega
    have hno_iso : ¬ (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5))) := by
      rintro (h15 | h14)
      · exact h15.elim fun e => by
          have hcard := Fintype.card_congr e.toEquiv
          rw [Fintype.card_fin] at hcard; omega
      · exact h14.elim fun e => by
          have hcard := Fintype.card_congr e.toEquiv
          rw [Fintype.card_fin] at hcard; omega
    constructor
    · constructor
      · rintro ⟨n, hn, hno⟩
        exact absurd (oriented_le_five_blowup_has_strong Q h1 h5 n hn).1 hno
      · intro hiso; exact absurd hiso hno_iso
    · constructor
      · rintro ⟨n, hn, hno⟩
        exact absurd (oriented_le_five_blowup_has_strong Q h1 h5 n hn).2 hno
      · intro hiso; exact absurd hiso hno_iso

end SeymourSNC
