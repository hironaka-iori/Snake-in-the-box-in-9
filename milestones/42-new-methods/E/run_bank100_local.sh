#!/bin/bash
# Local run requested by the coordinator: bank P=100, shards 0-3 of 40 (resumable).
cd "$(dirname "$0")/../../.."
for W in 0 1 2 3; do milestones/42-new-methods/E/regrow_shard.sh bank 100 $W 40; done
