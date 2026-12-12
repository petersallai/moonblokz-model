# moonblokz-model

Formal models of the MoonBlokz consensus: abstract, executable specifications checked against the guarantees of the [blockchain security model](https://github.com/petersallai/moonblokz-info/blob/main/moonblokz-blockchain-security-model.md) (DEC-465, DEC-466). The models are derived from the [Blockchain PRD](https://github.com/petersallai/moonblokz-info/blob/main/moonblokz-blockchain-prd.md); on any divergence the PRD wins, and a divergence found here is a finding to raise, not to model around.

## Models

| File | Scope | Properties |
|---|---|---|
| `blocktree.qnt` | One node's block tree: Ready intake with the FR22 switch and FR21 admissibility (DEC-154), the FR58 bound and its reclaim, lazy deletion in the durable store (a freed slot keeps its bytes until reused), head marks (DEC-467), twins with the FR70 hold, the FR71 twin round (round-opening and penalty-only fact blocks, the frozen run, type-4 approval evidence by `f + H`, one approved side per round, sibling retries), a crash at any point, the FR59 restart with the FR2 pick and the Ready-entry comparison, the fall-backs to Collecting (a failed switch restore, DEC-205; a failed FR3 pass over the marked candidate) with the slot-by-slot mark rewrite (DEC-469) and a lost mark | `safety`: local finality (`localFinality`; `final` only once matured, DEC-468), no weight lost at a restart (`restartKeepsWeight`, AR-029), the FR70 hold as specified (`twinHold`), no `final` confirmation disputed (`finalNeverDisputed`, DEC-274). DEC-277: every unapproved side at most `s + H − 1` (`unapprovedBounded`); an approval for the node's conflict lifts its hold (`approvalLiftsHold`). Observations, not guarantees: `noHeavierHead`, `twinKept`, `twinKeptAcrossRestart`, `markedTopIsHead` |

Each model is a parameterized module plus concrete instance modules, one per rule variant; the instances are what the tools run. `blocktree.qnt` runs FR2's pick at a restart as `blocktreeHighestTip` (before DEC-464), `blocktreeRanked` (DEC-464 as built) and `blocktreeMarked` / `blocktreeMarkedW6` (the head-mark rule, DEC-467). Twin rounds run as `blocktreeTimelySingle` / `blocktreeTimelySingleW6` (DEC-277's own setting: one twin pair, detected in time), `blocktreeTimely` / `blocktreeTimelyW6` (any number of conflicts), `blocktreeThreeTwins` (three twins of one conflict) and `blocktreeLateOneSide` (late detection on one side). Fixes examined: `blocktreeThreeTwinsKey` (the hold lifted by the conflict, DEC-474, adopted) and `blocktreeLatePenaltyLift` (a penalty-only fact block lifting the hold, rejected by DEC-475). Story 8.6: `blocktreeTwinsAsBuilt` (as built — a fact block never proves a fact block, Story 6.13 review P9, and the opener may pad its open run with its own blocks) and `blocktreeTwinsFixed` (D7 (a): any twin is provable; D8 (a): an open run takes only due replays, abstracted away, and its approval). Restart cases (Story 9.7, no twins): `blocktreeFallback` (DEC-469 as decided: every fall-back rewrites the marks), `blocktreeFallbackKeep` (a failed switch restore keeps them; only a failed FR3 pass rewrites) and `blocktreeDecay` (a programmed mark is lost). Calibrations: `blocktreeMarkedNoHold` (no FR70 hold), `blocktreeTimelyNoFreeze` (no frozen run). Scenario tests pin AR-029, a heavier but shorter branch, a branch re-admitted from a freed slot, the twin hold, a resolved round, the detour to a held twin, a restart onto a held twin, both views of one-sided late detection, a stranded third twin, an opener's two fact blocks at one position whose hold never lifts as built and resolves through an ordinary round with D7, and a padded run that pushes a nested conflict past its round bound as built and is refused with D8; a failed switch restore whose mark rewrite lets DEC-464 rewind a `final` block, its keep-the-marks alternative, and a lost head mark doing the same.

## Running

Requires [Quint](https://quint.sh) (`npm i -g @informalsystems/quint`); `quint verify` also needs Java 21 or later.

```sh
quint test blocktree.qnt --main blocktreeMarked                     # scenario tests
quint run blocktree.qnt --main blocktreeMarked --invariant safety \
  --max-steps 14 --max-samples 60000                                 # random simulation
quint verify blocktree.qnt --main blocktreeMarked --invariant safety \
  --max-steps 6                                                      # every state up to the bound (Apalache)
```

## License

MIT — see [LICENSE](./LICENSE).
