PREFIX ?= /usr/local
CC ?= cc
CFLAGS ?= -O2 -march=x86-64-v3
LDLIBS ?= -lgmp

all: gilx sumq

gilx: gil.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -DEXACT $(LDFLAGS) -o $@ $< $(LDLIBS)

sumq: sumq.c
	$(CC) $(CPPFLAGS) $(CFLAGS) $(LDFLAGS) -o $@ $< $(LDLIBS)

install: all
	install -d "$(PREFIX)/bin"
	install -m 0555 gilx "$(PREFIX)/bin/gilx"
	install -m 0555 sumq "$(PREFIX)/bin/sumq"

clean:
	rm -f gilx sumq

.PHONY: all install clean
