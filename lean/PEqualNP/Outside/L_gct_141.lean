import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_gct_141

noncomputable def c1 : ℝ := 262818296438 * 10 ^ 11 + 7702458406
noncomputable def c2 : ℝ := 315357758844 * 10 ^ 9 + 690494658
noncomputable def c3 : ℝ := 150303984092 * 10 ^ 9 + 195142770
noncomputable def c4 : ℝ := 673011295193 * 10 ^ 9 + 275874620

noncomputable def f (x : ℝ) : ℝ :=
  (c1 * x ^ 18 - c2 * x ^ 35) * (7705 + 21 * x ^ 25) -
    (-c3 + c4 * x ^ 4) * (8817 + 375016 * x ^ 13)

lemma f_cont : Continuous f := by
  unfold f
  fun_prop

lemma root_of_pos_neg {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨r, ⟨har, hrb⟩, hfr⟩ := intermediate_value_Icc' hab f_cont.continuousOn hmem
  refine ⟨r, lt_of_le_of_ne har ?_, lt_of_le_of_ne hrb ?_, hfr⟩
  · intro heq
    rw [← heq] at hfr
    linarith
  · intro heq
    rw [heq] at hfr
    linarith

lemma root_of_neg_pos {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r, a < r ∧ r < b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨r, ⟨har, hrb⟩, hfr⟩ := intermediate_value_Icc hab f_cont.continuousOn hmem
  refine ⟨r, lt_of_le_of_ne har ?_, lt_of_le_of_ne hrb ?_, hfr⟩
  · intro heq
    rw [← heq] at hfr
    linarith
  · intro heq
    rw [heq] at hfr
    linarith

lemma fp0 : 0 < f (1 / 2) := by unfold f c1 c2 c3 c4; norm_num
lemma fp1 : f (4 / 5) < 0 := by unfold f c1 c2 c3 c4; norm_num
lemma fp2 : 0 < f (8 / 9) := by unfold f c1 c2 c3 c4; norm_num
lemma fp3 : f 1 < 0 := by unfold f c1 c2 c3 c4; norm_num
lemma fp4 : 0 < f (9 / 8) := by unfold f c1 c2 c3 c4; norm_num
lemma fp5 : f (8 / 7) < 0 := by unfold f c1 c2 c3 c4; norm_num
lemma fp6 : 0 < f (22 / 19) := by unfold f c1 c2 c3 c4; norm_num
lemma fp7 : f (3 / 2) < 0 := by unfold f c1 c2 c3 c4; norm_num

end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  classical
  obtain ⟨r0, hr0a, hr0b, hfr0⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.fp0 PEqualNP.Outside.L_gct_141.fp1
  obtain ⟨r1, hr1a, hr1b, hfr1⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.fp1 PEqualNP.Outside.L_gct_141.fp2
  obtain ⟨r2, hr2a, hr2b, hfr2⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.fp2 PEqualNP.Outside.L_gct_141.fp3
  obtain ⟨r3, hr3a, hr3b, hfr3⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.fp3 PEqualNP.Outside.L_gct_141.fp4
  obtain ⟨r4, hr4a, hr4b, hfr4⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.fp4 PEqualNP.Outside.L_gct_141.fp5
  obtain ⟨r5, hr5a, hr5b, hfr5⟩ := PEqualNP.Outside.L_gct_141.root_of_neg_pos (by norm_num) PEqualNP.Outside.L_gct_141.fp5 PEqualNP.Outside.L_gct_141.fp6
  obtain ⟨r6, hr6a, hr6b, hfr6⟩ := PEqualNP.Outside.L_gct_141.root_of_pos_neg (by norm_num) PEqualNP.Outside.L_gct_141.fp6 PEqualNP.Outside.L_gct_141.fp7
  have hfeq : ∀ x : ℝ, PEqualNP.Outside.L_gct_141.f x = (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) := by
    intro x
    unfold PEqualNP.Outside.L_gct_141.f PEqualNP.Outside.L_gct_141.c1 PEqualNP.Outside.L_gct_141.c2 PEqualNP.Outside.L_gct_141.c3 PEqualNP.Outside.L_gct_141.c4
    norm_num
  refine ⟨{r0, r1, r2, r3, r4, r5, r6}, ?_, ?_⟩
  · repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat' constructor
      all_goals linarith
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr0⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr1⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr2⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr3⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr4⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr5⟩
    · exact ⟨by linarith, by rw [← hfeq]; exact hfr6⟩
