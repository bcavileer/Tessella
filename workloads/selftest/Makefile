PREFIX ?= /usr/local
BIN = $(PREFIX)/bin
CFLAGS ?= -O2 -Wall -Wextra -Werror -std=c11

.PHONY: all install check clean

all: selftest-shard

selftest-shard: selftest-shard.c
	$(CC) $(CFLAGS) -o $@ $<

install: selftest-shard
	install -d $(BIN)
	install -m 0755 selftest-shard selftest-validate selftest-gate $(BIN)/

# Known answers, run against the installed programs.
check:
	@set -e; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	for i in 0 1 2; do $(BIN)/selftest-shard $$i 3 10 >$$tmp/$$i.out 2>/dev/null; \
	  $(BIN)/selftest-validate $$tmp/$$i.out; done; \
	test "$$(cat $$tmp/2.out)" = "$$(printf 'range 20 30\nsum 245')"; \
	$(BIN)/selftest-gate 3 10 $$tmp/result $$tmp/0.out $$tmp/1.out $$tmp/2.out >/dev/null; \
	test "$$(cat $$tmp/result/total.txt)" = 435; \
	printf 'range 0 10\nsum 44\n' >$$tmp/bad.out; \
	if $(BIN)/selftest-validate $$tmp/bad.out 2>/dev/null; then \
	  echo 'selftest: validator accepted a wrong sum' >&2; exit 1; fi; \
	if $(BIN)/selftest-gate 3 10 $$tmp/missing $$tmp/0.out $$tmp/1.out 2>/dev/null; then \
	  echo 'selftest: gate accepted a missing shard' >&2; exit 1; fi; \
	echo 'selftest: check passed'

clean:
	rm -f selftest-shard
