# Terms: what the rewrite said, what it says now

"Source" is a work that uses the replacement in this sense, read for this pass or for `../PRIOR-ART.md`. Theorem names of the Isabelle development and request names
in small capitals are identifiers and stay as they are, so `roster`, `lane`, `convicts` and `steady` still occur inside theorem names.

## Terms

| Was | Now | Source |
|---|---|---|
| roster, member of a roster | validator set, validator | Tendermint light client (arXiv 2010.07031); Gasper (2003.03052) |
| lane; step | transaction; atomic transaction | Gray and Lamport (cs/0408036); Zhao (cs/0612083) |
| founding record, "the record" F | transaction descriptor | descriptive; "record" now means only an entry in an instance's state |
| anchor | trusted checkpoint, checkpoint | light clients: "trusted" block or state (2010.07031), checkpoint (ePrint 2021/1657) |
| entry (epoch, roster, numbers, H) | consensus state | IBC ICS-07, for what a verifier stores about a remote chain |
| true entry | canonical consensus state | after "canonical chain" (2003.03052) |
| walk; walks from an anchor | the sequence of consensus states verified from the checkpoint; "verified sequence" | sequential verification (2010.07031); "sequence of such handovers" (2209.08673) |
| successor of an entry | next consensus state | descriptive |
| hand-off | handover | handover messages (Agrawal, Neu, Tas, Zindros, 2209.08673) |
| closing digest | boundary digest | epoch boundary block (2003.03052, 4.1) |
| the numbers of a roster are sound; proper rule | valid quorum parameters; admissible threshold rule | descriptive |
| serves, serving roster | active, active validator set | active validators (2207.08392) |
| steady | correct | correct process (Tendermint, 1807.04938). Liveness is separate, which the text says |
| side, sides | participant, participants; in the partition proof, group | Zhao; Lamport's note |
| stranger | third party, adversary | standard |
| dead | crashed | standard |
| everything it is heard to say | every statement it certifies | descriptive |
| contradictory statements | incompatible statements | Ciobotaru et al. (ePrint 2022/1205). "Conflicting" is kept for digests, as in Casper |
| convict, conviction | identify as faulty, evidence, accountability | accountable safety (1710.09437, 2007.01560); "identify ... misbehaving" (2022/1205) |
| judge | auditor | IA-CCF (2105.13116) |
| leaves a record against | persistently excludes | no standard term; defined at first use |
| final certificate | outcome certificate | outcome: Gray and Lamport |
| relay | relayer | IBC; SoK on cross-ledger communication (ePrint 2019/1128) |
| engaged | has voted | the yes vote of two-phase commit (Skeen; Gray and Lamport) |
| dark run, split run | isolated execution, partitioned execution | standard partition argument |
| the price | the liveness requirement; lower bound on liveness | the paper's abstract |
| the exit, leaving together | cooperative termination | the cooperative termination protocol of two-phase commit |
| one object, several lanes; double sale | double spending | ZLB (2007.10541) |
| joint holding, holder | joint custody, custodian | common usage |
| co-signed lock | co-signed lock | kept |
| sealed payload | payload encrypted to an outcome | witness and threshold encryption usage |
| owner that is short | owner that is worse off | Herlihy, Liskov, Shrira (1905.09743) |
| planted entry | entry inserted by an unsafe validator set | descriptive |

## Terms that stay although the paper coins them

- **timely** certificate: one that existed while its validator set was safe. No standard term was found; defined in Section 6.5.
- **canonical** consensus state and **safe for T**: "safe" alone is a bound on corrupt validators and says nothing about when. Defined in Section 6.5.
- **persistently excludes**: Appendix A.4 only.
- **arbiter**: standard in fair exchange (Kupcu and Lysyanskaya, ePrint 2009/069) for the party that decides an exchange. Here it is an instance.

## Headings

| Was | Now |
|---|---|
| The problem | Introduction |
| What is asked; The answer | Problem statement; Approach and results |
| What an instance can say | Instances and finality certificates |
| Safe; Convicted; Time | Safety; Accountability; Network model |
| A chain of arbiters | The commit protocol |
| Only the first arbiter reads a clock | A single deadline, at the first arbiter |
| A lock has no timer | Locks without timeouts |
| Each side checks everything | Verification by every participant |
| Every instance that the step touches locks, and the record names versions | Object versions and replay protection |
| An arbiter never forgets and never falls silent | Permanent outcome records |
| A record goes stale at the participant | Expiry of descriptors |
| Why one safe arbiter is enough | Safety |
| What Alice can lose; What the loss leaves | Containment of losses; Evidence |
| Why every arbiter must answer | A lower bound on liveness |
| When rosters change | Validator-set changes |
| Whose signatures count | Trusted checkpoints and consensus states |
| How many are needed | Signature thresholds |
| Until when a roster may speak | Retired validator sets |
| The rules | Signing and verification rules |
| What "safe" has to mean | Safety across validator-set changes |
| When two rosters certified the outcomes | Accountability across validator-set changes |
| Follow the record | Locating the faulty validator set |
| What a roster inherits must not frame it | State inherited from an unsafe validator set |
| What cannot be opened | Unavailable state |
| (Limits, first paragraph, and B.1) | Double spending by an unsafe participant (new section of the body) |
| What is proved | Formal results |
| Limits | Limitations |
| The fence; Three shortcuts; The price (Appendix A) | One chain across validator-set changes; Insufficient verification rules; Lower bound on liveness |
| Leaving together when an arbiter has died; Payloads sealed to the outcome (Appendix B) | Cooperative termination after an arbiter crash; Payloads encrypted to the outcome |
