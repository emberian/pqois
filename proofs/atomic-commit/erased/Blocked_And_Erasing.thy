(* What erasure does not exclude. In the two executions that block a correct participant under the rules without confirmations, the validator set that forks at a handover is corrupt
   while it is active, and it signs nothing late. So they are executions under the erasure hypothesis too. What removes the blocking is a change of the rules. *)
theory Blocked_And_Erasing
  imports Atomic_Commit_Rosters.Commit_Blocked Atomic_Commit_Rosters.Exit_Blocked Atomic_Commit_Confirmed.Closed_Epochs
begin

text \<open>Nobody signs anything after time 0. This is more than \<open>erases\<close> asks, which is about members that signed a closing digest while honest.\<close>

theorem commit_blocked_signs_nothing_late: "Commit_Blocked.csent X t' e m = Commit_Blocked.csent X t e m"
  by (simp add: Commit_Blocked.csent_def)

theorem exit_blocked_signs_nothing_late: "Exit_Blocked.bsent X t' e m = Exit_Blocked.bsent X t e m"
  by (simp add: Exit_Blocked.bsent_def)

text \<open>So the hypothesis holds of every instance in both, for whatever state machine.\<close>

theorem blocked_executions_erase:
  "instance_run ch st stp hnd (Commit_Blocked.csent X) (Commit_Blocked.ccorrupt X) \<Longrightarrow> instance_run.erases ch hnd (Commit_Blocked.csent X) (Commit_Blocked.ccorrupt X)"
  "instance_run ch' st' stp' hnd' (Exit_Blocked.bsent Y) (Exit_Blocked.bcorrupt Y) \<Longrightarrow> instance_run.erases ch' hnd' (Exit_Blocked.bsent Y) (Exit_Blocked.bcorrupt Y)"
  using commit_blocked_signs_nothing_late exit_blocked_signs_nothing_late by (simp_all add: instance_run.erases_def) metis+

text \<open>The set that forks is corrupt from the beginning.\<close>

theorem forking_sets_corrupt: "Commit_Blocked.ccorrupt Commit_Blocked.P t 1 = {()}" "Exit_Blocked.bcorrupt Exit_Blocked.R t 1 = {()}"
  by (simp_all add: Commit_Blocked.ccorrupt_def Exit_Blocked.bcorrupt_def)

end
