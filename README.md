# moonblokz-model

Formal models of the MoonBlokz consensus: abstract, executable specifications checked against the guarantees of the [blockchain security model](https://github.com/petersallai/moonblokz-info/blob/main/moonblokz-blockchain-security-model.md) (DEC-465, DEC-466). The models are derived from the [Blockchain PRD](https://github.com/petersallai/moonblokz-info/blob/main/moonblokz-blockchain-prd.md); on any divergence the PRD wins, and a divergence found here is a finding to raise, not to model around.

## Models

| File | Scope | Properties |
|---|---|---|
| `blocktree.qnt` | One node's block tree: Ready intake with the FR22 switch, the FR58 bound and its reclaim, a crash at any point, the FR59 restart with the FR2 pick and the Ready-entry comparison | local finality (`localFinality`, `maturedFinality`), no weight lost at a restart (`restartKeepsWeight`, AR-029), no heavier admissible head (`noHeavierHead`); `safety` is all four |

Each model is a parameterized module plus concrete instance modules, one per rule variant; the instances are what the tools run. `blocktree.qnt` has six: `blocktree<Rule>[Atomic]`, where `<Rule>` is FR2's pick inside one tree — `HighestTip` (before DEC-464), `Ranked` (DEC-464, the FR21 order), `HeavierThenHigher` (value, then tip sequence) — and `Atomic` makes a head move and its reclaim one step (without it a crash may fall between them). Its scenario tests pin AR-029 and the finality-across-restart counterexample.

## Running

Requires [Quint](https://quint.sh) (`npm i -g @informalsystems/quint`); `quint verify` also needs Java 21 or later.

```sh
quint test blocktree.qnt --main blocktreeRanked                     # scenario tests (AR-029 calibration)
quint run blocktree.qnt --main blocktreeRanked --invariant safety \
  --max-steps 14 --max-samples 60000                                 # random simulation
quint verify blocktree.qnt --main blocktreeRanked --invariant safety \
  --max-steps 6                                                      # every state up to the bound (Apalache)
```

## License

MIT — see [LICENSE](./LICENSE).
